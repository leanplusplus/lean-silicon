-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public meta import Lean
public import X86.Encode.Encoder
public import X86.Proofs.Encode.Rows
public import X86.Proofs.Encode.GetsRow
public import X86.Proofs.Encode.PutsRow

/-! `forms_decode C` proves that the forms of the instructions under constructor `C` decode to them,
and `lines_encode ls` that what the lines read has a form. Both follow each line, reader by reader,
and use the lemmas named after the reader. -/

public meta section
namespace X86.Encode.Prover
open Lean Meta Elab Decode

structure Env where
  /-- The fields of each line. -/
  lines : Array (Nat × Nat × Expr × Expr)
  lemmas : Std.HashMap (Name × String) (Array Name)
  checked : IO.Ref (Std.HashMap Expr Bool)
  /-- The failure furthest into the proof. -/
  deepest : IO.Ref (Nat × MessageData)
  depth : Nat
  /-- Also run the checks that are otherwise left to the kernel. -/
  careful : Bool

abbrev M := ReaderT Env MetaM

def stuck {α : Type} (why : MessageData) : M α := do
  let found := ((← read).depth + 1, ← addMessageContext why)
  (← read).deepest.modify fun old => if old.1 < found.1 then found else old
  failure

def deeper (n : Nat) : M Unit → M Unit := withReader fun e => { e with depth := e.depth + n }

/-- A way out, whose failure says nothing. -/
def quietly (x : M Unit) : M Unit := do
  let deepest ← IO.mkRef default
  withReader ({ · with deepest }) x

def evaluate (e : Expr) : MetaM Expr := do
  ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) (← instantiateMVars e))

def same (a b : Expr) : MetaM Bool := do
  ofExceptKernelException (Kernel.isDefEq (← getEnv) {} a b)

def number (e : Expr) : MetaM Nat := do
  let some n := (← evaluate e).rawNatLit? | throwError "not a number{indentExpr e}"
  return n

def holds (b : Expr) : M Bool := do
  if b.hasMVar then stuck m!"undetermined: {b}"
  if let some value := (← (← read).checked.get)[b]? then return value
  let value := (← evaluate b).isConstOf ``true
  unless b.hasFVar do (← read).checked.modify (·.insert b value)
  return value

def variantsOf (rows : Expr) : MetaM Expr := do
  mkAppM ``List.map #[← mkAppOptM ``Prod.snd #[mkConst ``Nat, mkConst ``Variant], rows]

/-- A form written like the line covers it. -/
def likely (b : Expr) : M Bool := do
  let (``covers, #[_, first, _, variants, rows]) := b.getAppFnArgs | return false
  if (← read).careful || !rows.getAppArgs.contains first then return false
  same variants (← variantsOf rows)

partial def elements (e : Expr) : MetaM (List Expr) := do
  let e ← whnf e
  if e.isAppOf ``List.nil then return []
  unless e.isAppOfArity ``List.cons 3 do throwError "not a list{indentExpr e}"
  return (← whnfCore (e.getArg! 1)) :: (← elements (e.getArg! 2))

partial def readerOf (m : Expr) : MetaM Expr := do
  let m ← whnfCore m
  if m.isAppOfArity ``Line.read 1 then readerOf ((← whnf m.appArg!).getArg! 3) else return m

def fieldsOf (line : Expr) : MetaM (Nat × Nat × Expr × Expr) := do
  let l ← whnf line
  return (← number (l.getArg! 0), ← number (l.getArg! 1), l.getArg! 2, ← readerOf (l.getArg! 3))

def run {α : Type} (x : M α) : MetaM α := do
  let lines ← (← elements (mkConst ``lines)).mapM fieldsOf
  let mut lemmas : Std.HashMap (Name × String) (Array Name) := {}
  for (n, c) in (← getEnv).constants.map₁ do
    if let .str p s := n then
      if (c.isTheorem || c.isAxiom) && (`X86.Encode).isPrefixOf p && !n.isInternalDetail then
        let key := if p.getString! == "Row" then (p.getPrefix, "") else (p, (s.splitOn "_").head!)
        lemmas := lemmas.alter key fun a => some ((a.getD #[]).push n)
  let sorted := lemmas.map fun _ a => a.qsort fun a b => b.toString < a.toString
  let openDecls := [`X86.Insn, `X86.Decode].map (.simple · [])
  withTheReader Core.Context ({ · with maxHeartbeats := 0, currNamespace := `X86.Encode, openDecls })
    (x.run ⟨lines.toArray, sorted, ← IO.mkRef {}, ← IO.mkRef default, 0, false⟩)

def named (judgement : Name) (reader : String) : M (List Name) :=
  return ((← read).lemmas.getD (judgement, reader) #[]).toList

def readerName (m : Expr) : String := match m.getAppFn with
  | .const (.str _ s) _ => s
  | _ => ""

def firstOf (ways : List (M Unit)) : M Unit := do
  for way in ways.dropLast do
    let s ← Meta.saveState
    try return ← way catch _ => s.restore
  ways.getLastD failure

/-- A failure names the opcode and the deepest step that failed. -/
def explain (what : String) (opcode : Nat) (x : M Unit) : M Unit := do
  let deepest ← IO.mkRef default
  tryCatchRuntimeEx (withReader ({ · with deepest }) x) fun e => do
    let why ← if e.isRuntime then pure e.toMessageData else Prod.snd <$> deepest.get
    throwError
      "opcode {(String.ofList (Nat.toDigits 16 opcode)).toUpper}: {what}.\nLast step: {why}"

/-- Applies a lemma. Argument `key` must match as written. Returns the premises. -/
def use (g : MVarId) (lemma : Name) (key : Option Nat := none) : MetaM (List MVarId) := do
  let c ← mkConstWithFreshMVarLevels lemma
  let (xs, _, type) ← forallMetaTelescope (← inferType c)
  let goal := (← instantiateMVars (← g.getType)).headBeta
  if let some k := key then
    unless ← withReducible (isDefEq (type.getArg! k) (goal.getArg! k)) do failure
  let opens (_ : Meta.Config) (c : ConstantInfo) : CoreM Bool :=
    return ![``Bind.bind, ``Pure.pure, ``Operands.merge].contains c.name && !(← isIrreducible c.name)
  unless ← withCanUnfoldPred opens (isDefEq type goal) do failure
  g.assign (mkAppN c xs)
  xs.toList.map (·.mvarId!) |>.filterM fun x => return !(← x.isAssigned) && (← isProp (← x.getType))

def restate (g : MVarId) (type : Expr) : MetaM MVarId := do
  let h ← mkFreshExprSyntheticOpaqueMVar type
  g.assign h
  return h.mvarId!

/-- The variable on which evaluation waits. -/
partial def waitsOn (e : Expr) : MetaM (Option FVarId) := do
  let e ← evaluate e
  if let .fvar x := e then return x
  if let .proj _ _ s := e then return ← waitsOn s
  if let .const c _ := e.getAppFn then
    if let .recInfo r ← getConstInfo c then
      if let some x ← waitsOn (e.getArg! r.getMajorIdx) then return x
  return (collectFVars {} e).fvarIds[0]?

partial def split (g : MVarId) (x : FVarId) : MetaM (List MVarId) := g.withContext do
  let type ← whnf (← x.getType)
  if let .inductInfo info ← getConstInfo type.getAppFn.constName! then
    for index in type.getAppArgs[info.numParams:] do
      if index.hasFVar && !index.isFVar then return ← split g (collectFVars {} index).fvarIds[0]!
  return (← g.cases x).toList.map (·.mvarId)

def merged (parts : Expr) : MetaM Expr :=
  return (← elements parts).foldr (mkApp2 (mkConst ``Operands.merge)) (mkConst ``blank)

partial def unmerged (o : Expr) : List Expr :=
  if let (``Operands.merge, #[a, b]) := o.getAppFnArgs then a :: unmerged b else []

/-- The reader takes all the parts that are left. -/
def takesRest (m : Expr) : M Bool := do
  (← named ``Puts (readerName m)).anyM fun n =>
    return (← getConstInfo n).type.getForallBody.appArg!.isAppOf ``join

inductive Forms
  | nil
  | append (a b : Expr)
  | onlyIf (test forms : Expr)
  | entry (code : Nat) (rows operands : Expr)
  | waits (x : FVarId)

partial def view (e : Expr) : MetaM Forms := do
  let e ← whnfCore e
  let entry (rows : Name) (place : Nat) : MetaM Forms := do
    let args ← e.getAppArgs.pop.mapM (transform · fun x => do
      let field := (← getProjectionFnInfo? x.getAppFn.constName).any (!·.fromClass)
      if field then return .done (← whnfR x) else return .continue)
    if let some a := args.find? (·.hasFVar) then
      return .waits (collectFVars {} a).fvarIds[0]!
    let code ← number args[place]!
    return .entry code (mkAppN (mkConst rows) (args.set! place (mkNatLit code))) (← merged e.appArg!)
  match e.getAppFnArgs with
  | (``List.nil, _) => return .nil
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) => return .append a b
  | (``onlyIf, #[a, b]) => return .onlyIf a b
  | (``Encode.op, #[_, _, _]) => entry ``opRows 0
  | (``Encode.map4, #[_, _, _]) => entry ``map4Rows 0
  | (``vectorIf, #[_, _, _, _, _]) => entry ``vectorRows 2
  | _ =>
    unless ← isMatcherApp e do
      if let some e ← unfoldDefinition? e then return ← view e
    let some x ← waitsOn e | throwError "cannot list{indentExpr e}"
    return .waits x

mutual

partial def solveAll (gs : List MVarId) : M Unit := deeper 1 (gs.forM solve)

partial def tryLemmas (g : MVarId) (names : List Name) (key : Option Nat) : List (M Unit) :=
  names.map fun n => do
    solveAll (← use g n key)
    if n == ``Twin.bind then
      let some proof ← getExprMVarAssignment? g | unreachable!
      let some a ← proof.getAppArgs.findM? (fun x => notM x.mvarId!.isAssigned) | return
      let first ← instantiateMVars (← inferType (proof.getRevArg! 3))
      let #[α, slots, m, o] := first.getAppArgs | unreachable!
      solve (← mkFreshExprMVar (mkApp5 (mkConst ``Puts) α slots m a o)).mvarId!

partial def solve (g : MVarId) : M Unit := g.withContext do
  let type := (← instantiateMVars (← g.getType)).headBeta
  if type.isForall then return ← solve (← (← restate g type).intros).2
  match type.getAppFnArgs with
  | (``Eq, #[_, a, b]) =>
    if b.isConstOf ``true then
      unless ← likely a <||> holds a do stuck m!"this check is false: {a}"
    else unless ← isDefEq a b do stuck m!"these differ: {type}"
    g.assign (← mkEqRefl b)
  | (``And, _) => solveAll (← use g ``And.intro)
  | (``Selects, #[_, _, _, rows]) =>
    let [h] ← use g ``Selects.mk | unreachable!
    let some (_, a, b) := (← instantiateMVars (← h.getType)).eq? | unreachable!
    unless ← pure !(← read).careful <||> same a b do
      stuck m!"the decoder may pick another line for {rows}"
    h.assign (← mkEqRefl a)
  | (``Picks, _) => g.assumption
  | (``Puts, _) => chain g type 2 (some 4)
  | (``Twin, _) => chain g type 2 (some 3)
  | (``Gets, _) | (``Undoes, _) => chain g type 3 none
  | (``Good, #[i, fs]) => good g i fs
  | (``Done, #[_, _, fs, o]) =>
    let waiting ← IO.mkRef none
    firstOf ([done g fs waiting] ++ (tryLemmas g (← named ``Done "") none).map quietly ++ [do
      let some x ← waiting.get | stuck m!"{fs} has no form with the parts {o}"
      solveAll (← split g x)])
  | (``Covers, #[forms, l]) =>
    let (first, count, variants, read) ← fieldsOf l
    let g ← restate g (mkApp2 (mkConst ``Covers) forms
      (mkApp4 (mkConst ``Line.mk) (mkNatLit first) (mkNatLit count) variants read))
    explain "no form in Encode/Map writes what this decoder line reads" first <| firstOf <|
      tryLemmas g [``Covers.gets] none ++ (tryLemmas g (← named ``Covers "") none).map quietly
  | (``Every, #[p, ls]) =>
    let mut g := g
    for l in ← elements ls do
      let [x, rest] ← use g ``Every.cons | unreachable!
      try solve (← restate x (mkApp p l)) catch e =>
        unless (← read).careful do throw e
        logError e.toMessageData
        x.assign (← mkSorry (mkApp p l) true)
      g := rest
    discard (use g ``Every.nil)
  | _ => stuck m!"no rule for {type}"

/-- One step along a reader. -/
partial def chain (g : MVarId) (type : Expr) (place : Nat) (key : Option Nat) : M Unit := do
  let j := type.getAppFn.constName!
  let m ← whnfCore (type.getArg! place)
  let mut args := type.getAppArgs.set! place m
  if let some k := key then
    if let some part ← whnfUntil args[k]! (.str `X86.Encode (readerName m)) then
      args := args.set! k part
    else if ← pure (args[k]!.isAppOf ``Operands.merge) <&&> takesRest m then
      args := args.set! k (mkApp (mkConst ``join) (← mkListLit (mkConst ``Operands) (unmerged args[k]!)))
  let g ← restate g (mkAppN type.getAppFn args)
  let rules (names : List String) : List Name := names.map j.str
  let (head, names) ← match m.getAppFnArgs with
    | (``Bind.bind, #[_, _, _, _, x, _]) =>
      let own := if x.isAppOf ``Bind.bind || x.isAppOf ``Pure.pure || (← takesRest x) then ["map"]
        else if j != ``Gets then ["bind", "skip"] else if x.isAppOf ``DecodeM.mayReject then
        ["mayReject"] else if x.isAppOf ``DecodeM.reservedIf && x.appArg!.isConstOf ``true then
        ["reserved"] else ["step", "bind", "skip"]
      pure (x, rules own)
    | _ =>
      let own := if j == ``Twin then ["same", "last"] else if j == ``Puts then ["last"] else []
      pure (m, (← named j (readerName m)) ++ rules own)
  let last : M Unit := do
    guard (j == ``Gets && !m.isAppOf ``Bind.bind && !m.isAppOf ``Pure.pure &&
      (type.getArg! 0).isConstOf ``Instr)
    let [h] ← use g ``Gets.last | unreachable!
    firstOf (tryLemmas h (``Gets.undoes :: names) none)
  let cases : M Unit := do
    let some x := head.getAppArgs.reverse.find? (·.isFVar) | failure
    guard (j == ``Gets && m.isAppOf ``Bind.bind)
    solveAll (← split g x.fvarId!)
  let tails ← if m.isAppOf ``Bind.bind then named j "" else pure []
  firstOf (tryLemmas g names (key <|> some place) ++ tryLemmas g tails (some place) ++
    [last, cases, stuck m!"the reader {head} has no lemma in {j} that fits"])
  let slots ← instantiateMVars (type.getArg! (place - 1))
  if slots.isMVar then slots.mvarId!.assign (← mkListLit (mkConst ``Slot) [])

partial def good (g : MVarId) (i fs : Expr) : M Unit := do
  let goal (fs : Expr) := restate g (mkApp2 (mkConst ``Good) i fs)
  let plain : M Unit := do
    match ← view fs with
    | .nil => g.assign (mkApp (mkConst ``Good.nil) i)
    | .append a b => solveAll (← use (← goal (← mkAppM ``HAppend.hAppend #[a, b])) ``Good.append)
    | .waits x => solveAll (← split g x)
    | .onlyIf test forms =>
      if !test.hasFVar then
        if ← holds test then good g i forms else g.assign (mkApp (mkConst ``Good.nil) i)
        return
      if test.isAppOf ``and then
        return ← solveAll (← use (← goal (mkApp2 (mkConst ``onlyIf) test forms)) ``Good.onlyIfAnd)
      firstOf [do
        let (``BEq.beq, #[_, _, a, b]) := test.getAppFnArgs | failure
        guard (a.isFVar && !(← getLCtx).any (·.type.containsFVar a.fvarId!))
        let h ← mkFreshExprSyntheticOpaqueMVar
          (mkApp2 (mkConst ``Good) (i.replaceFVar a b) (forms.replaceFVar a b))
        g.assign (← mkAppOptM ``Good.onlyIfEq
          #[none, none, ← mkLambdaFVars #[a] i, ← mkLambdaFVars #[a] forms, a, b, h])
        solve h.mvarId!,
        do solveAll (← split g (collectFVars {} test).fvarIds[0]!)]
    | .entry code rows o =>
      let near := (← read).lines.filter fun (first, count, _) =>
        first ≤ code + 1 && code < first + count
      let variants ← variantsOf rows
      let meant ← near.findM? fun (_, _, vs, _) => same vs variants
      let (what, tried) := ("no decoder line reads this form back", meant.toList ++ near.toList)
      explain what code <| firstOf <| tried.map fun (first, _, _, reader) => do
        let instr := mkConst ``Instr
        let slots ← mkFreshExprMVar (mkConst ``Slots)
        let h ← mkFreshExprSyntheticOpaqueMVar (mkApp5 (mkConst ``Puts) instr slots reader i o)
        deeper (if first ≤ code then 50 else 0) (solve h.mvarId!)
        let g ← goal (mkApp2 (mkConst ``entry) rows o)
        deeper 100 <| firstOf <| [``Good.entry, ``Good.twin].map fun n => do
          let puts :: rest ← use g n | unreachable!
          discard (isDefEq (← puts.getType) (← inferType h))
          puts.assign h
          solveAll rest
  firstOf (tryLemmas g (← named ``Good "") (some 1) ++ [plain])

partial def done (g : MVarId) (fs : Expr) (waiting : IO.Ref (Option FVarId)) : M Unit := do
  let type := (← instantiateMVars (← g.getType)).headBeta
  let goal (fs : Expr) := restate g (mkAppN type.getAppFn (type.getAppArgs.set! 2 fs))
  match ← view fs with
  | .nil => failure
  | .waits x =>
    let lctx ← getLCtx
    waiting.modify fun y => if y.all (fun y => (lctx.get! x).index < (lctx.get! y).index) then x else y
    failure
  | .onlyIf test forms => if ← holds test then done (← goal forms) forms waiting else failure
  | .append a b =>
    let g ← goal (← mkAppM ``HAppend.hAppend #[a, b])
    firstOf [do done (← use g ``Done.left).head! a waiting,
      do done (← use g ``Done.right).head! b waiting]
  | .entry _ rows o =>
    unless ← withReducible (isDefEq o type.appArg!) <||> alike o type.appArg! do failure
    solveAll (← use (← goal (mkApp2 (mkConst ``entry) rows type.appArg!)) ``Done.entry)

/-- The same writers, with arguments that evaluate alike. -/
partial def alike (a b : Expr) : M Bool := do
  let b ← if b.isAppOf ``join && !a.isAppOf ``join then merged b.appArg! else pure b
  unless a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs do return false
  if a.isAppOf ``Operands.merge then
    alike a.appFn!.appArg! b.appFn!.appArg! <&&> alike a.appArg! b.appArg!
  else (a.getAppArgs.zip b.getAppArgs).allM fun (x, y) => isDefEq x y

end

def proof (type : Expr) (tactic : MVarId → M Unit) : M Expr := do
  let g ← mkFreshExprSyntheticOpaqueMVar type
  tactic g.mvarId!
  instantiateMVars g

def add (name : Name) (type value : Expr) : MetaM Unit :=
  withOptions (Elab.async.set · false) (addDecl (.thmDecl { name, levelParams := [], type, value }))

/-- Proofs are found in parallel. One that the kernel rejects is sought again with care. -/
def proveAll (goals : List (Name × Expr)) : M Unit := do
  let env ← read
  let context ← readThe Meta.Context
  let find ← Core.wrapAsync (fun type => (proof type solve env).run' context) none
  let tasks ← goals.mapM fun (_, type) => EIO.asTask (find type)
  for (name, type) in goals, task in tasks do
    let before ← getEnv
    try add name type (← MonadExcept.ofExcept task.get) catch _ =>
      setEnv before
      try add name type (← proof type solve { env with careful := true }) catch e =>
        setEnv before
        logError m!"{name}: {e.toMessageData}"
        add name type (← mkSorry type true)

def goodFor (i : Expr) : Expr := mkApp2 (mkConst ``Good) i (mkApp (mkConst ``forms) i)

scoped elab "forms_decode " cs:ident* : command => Command.liftTermElabM do run do
  let families ← cs.toList.mapM fun c => do
    let c := ``Instr ++ c.getId
    let family := (← getConstInfo c).type.bindingDomain!
    let name := (`X86.Encode.decodes).str c.getString!
    let cases ← (← getConstInfoInduct family.constName!).ctors.mapM fun k => do
      let type ← forallTelescope (← getConstInfo k).type fun xs _ =>
        mkForallFVars xs (goodFor (mkApp (mkConst c) (mkAppN (mkConst k) xs)))
      return (name.appendAfter s!"_{k.getString!}", type)
    return (name, Expr.forallE `i family (goodFor (mkApp (mkConst c) (.bvar 0))) .default, cases)
  proveAll (families.flatMap (·.2.2))
  for (name, type, cases) in families do
    add name type <| ← proof type fun g => do
      let (x, g) ← g.intro1
      for g in ← split g x, (lemma, _) in cases do g.withContext (discard (use g lemma))

partial def parts (ls : Expr) : List Expr :=
  if let (``HAppend.hAppend, #[_, _, _, _, a, b]) := ls.getAppFnArgs then parts a ++ [b] else [ls]

scoped elab "lines_encode " ls:ident : command => Command.liftTermElabM do run do
  let goal (ls : Name) := ((`X86.Encode.encodes).str ls.getString!,
    mkApp2 (mkConst ``Every) (mkApp (mkConst ``Covers) (mkConst ``forms)) (mkConst ls))
  let all := `X86.Decode ++ ls.getId
  let first :: rest := (parts (← getConstInfo all).value!).filterMap (goal <$> ·.constName?)
    | proveAll [goal all]
  proveAll (first :: rest)
  add (goal all).1 (goal all).2 <|
    ← rest.foldlM (fun p row => mkAppM ``Every.append #[p, mkConst row.1]) (mkConst first.1)

end X86.Encode.Prover
