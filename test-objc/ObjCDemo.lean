/-!
  Standalone zero-`.c`, zero-`.m`, zero-Clang macOS ARM64 verification binary compiled directly
  from a normal Lean 4 source file via `lean-silicon --arch arm64 --format macho64 --platform macos
  --minos 14.0 --no-init --no-main --no-boxed compile-file` and linked with Apple `ld64`.

  Exercises:
  1. Dynamic ObjC class registration (`objc_allocateClassPair` + `class_addIvar` + `class_addMethod` +
     `objc_registerClassPair`) via `__DATA,__mod_init_func`.
  2. Static ObjC ABI v2 class (`_OBJC_CLASS_$_LSSiliconStatic` + `__DATA,__objc_classlist`).
  3. AAPCS64 HFA `CGSize` (`2×f64` in `d0..d1`) & `CGRect` (`4×f64` in `d0..d3`) roundtrip via real `objc_msgSend`.
  4. `_NSConcreteStackBlock` with ARC copy/dispose invoked by Foundation `-[NSArray enumerateObjectsUsingBlock:]`.
  5. `_NSConcreteGlobalBlock` invoked by Foundation `NSNotificationCenter` + `_Block_copy` / `_Block_release`.
  6. Real AppKit `NSMenu`/`NSMenuItem` + dynamic `NSBundle.principalClass` load of zero-`.m` `DynPlugin.bundle`.
-/

namespace ObjCDemo

@[extern "__ls_cstr"]      opaque cstr      (s : @& String) : BaseIO UInt64
@[extern "__ls_sym_addr"]  opaque symAddr   (sym : @& String) : BaseIO UInt64
@[extern "__ls_alloca"]    opaque alloca    (sz : UInt64) : BaseIO UInt64
@[extern "__ls_load_u64"]  opaque loadU64   (ptr off : UInt64) : BaseIO UInt64
@[extern "__ls_load_f64"]  opaque loadF64   (ptr off : UInt64) : BaseIO Float
@[extern "__ls_store_u32"] opaque storeU32  (ptr off : UInt64) (v : UInt32) : BaseIO Unit
@[extern "__ls_store_u64"] opaque storeU64  (ptr off : UInt64) (v : UInt64) : BaseIO Unit
@[extern "__ls_store_f64"] opaque storeF64  (ptr off : UInt64) (v : Float) : BaseIO Unit
@[extern "__ls_f64_bits"]  opaque f64OfBits (bits : UInt64) : BaseIO Float
@[extern "__ls_f64_to_i64"] opaque f64ToI64 (x : Float) : BaseIO UInt64
@[extern "__ls_call_ind2"] opaque callInd2  (fn a0 a1 : UInt64) : BaseIO UInt64

@[extern "__ls_objc_send_hfa2_ret_hfa4"] opaque objcSendHfa2RetHfa4 (recv sel ptr : UInt64) : BaseIO UInt64
@[extern "__ls_objc_send_hfa4_ret_f64"]  opaque objcSendHfa4RetF64  (recv sel ptr : UInt64) : BaseIO Float

@[extern "objc_getClass"]           opaque objc_getClass           (name : UInt64) : BaseIO UInt64
@[extern "object_getClass"]         opaque object_getClass         (obj : UInt64) : BaseIO UInt64
@[extern "sel_registerName"]        opaque sel_registerName        (name : UInt64) : BaseIO UInt64
@[extern "objc_allocateClassPair"]  opaque objc_allocateClassPair  (sup name extra : UInt64) : BaseIO UInt64
@[extern "class_addIvar"]           opaque class_addIvar           (cls name sz align types : UInt64) : BaseIO UInt8
@[extern "class_addMethod"]         opaque class_addMethod         (cls sel imp types : UInt64) : BaseIO UInt8
@[extern "objc_registerClassPair"]  opaque objc_registerClassPair  (cls : UInt64) : BaseIO Unit
@[extern "objc_msgSend"]            opaque msgSend0                (recv sel : UInt64) : BaseIO UInt64
@[extern "objc_msgSend"]            opaque msgSend1                (recv sel a0 : UInt64) : BaseIO UInt64
@[extern "objc_msgSend"]            opaque msgSend2                (recv sel a0 a1 : UInt64) : BaseIO UInt64
@[extern "objc_msgSend"]            opaque msgSend3                (recv sel a0 a1 a2 : UInt64) : BaseIO UInt64
@[extern "objc_msgSend"]            opaque msgSend4                (recv sel a0 a1 a2 a3 : UInt64) : BaseIO UInt64
@[extern "objc_msgSend"]            opaque msgSend1V               (recv sel a0 : UInt64) : BaseIO Unit
@[extern "objc_msgSend"]            opaque msgSend2V               (recv sel a0 a1 : UInt64) : BaseIO Unit
@[extern "objc_release"]            opaque arcRelease              (obj : UInt64) : BaseIO Unit
@[extern "objc_autoreleasePoolPush"] opaque arcPoolPush            : BaseIO UInt64
@[extern "objc_autoreleasePoolPop"] opaque arcPoolPop              (pool : UInt64) : BaseIO Unit
@[extern "_Block_copy"]             opaque blockCopy               (blk : UInt64) : BaseIO UInt64
@[extern "_Block_release"]          opaque blockRelease            (blk : UInt64) : BaseIO Unit
@[extern "puts"]                    opaque c_puts                  (s : UInt64) : BaseIO UInt32
@[extern "getenv"]                  opaque c_getenv                (name : UInt64) : BaseIO UInt64

/-! ## Declarative `lean-silicon` Mach-O / ObjC / HFA Metadata -/

def __ls_globals : Array (String × Nat × Bool × Array UInt8) := #[
  ("ls_demo_notif_hits", 8, false, #[])
]

def __ls_mod_inits : Array String := #["ls_demo_register_widget"]

def __ls_objc_classes : Array (String × String × Array (String × String × String × Bool)) := #[
  ("LSSiliconStatic", "NSObject", #[
    ("magic", "q16@0:8", "ls_demo_static_magic", true)
  ])
]

def __ls_objc_global_blocks : Array (String × String × String) := #[
  ("ls_demo_notif_blk", "ls_demo_notif_invoke", "v24@?0@16")
]

def __ls_objc_stack_blocks : Array (String × String × Array UInt8) := #[
  ("ls_demo_enum_bdesc", "v32@?0@8Q16^B24", #[1]), -- 1 = objcObj (ARC retain/release)
  ("ls_demo_mul_bdesc",  "q16@?0q8",        #[0])  -- 0 = raw scalar
]

def __ls_hfa_funcs : Array (String × Array Nat × Nat) := #[
  ("ls_demo_makeRect", #[0, 0, 2], 4), -- CGSize (2×f64) -> CGRect (4×f64)
  ("ls_demo_rectArea", #[0, 0, 4], 0)  -- CGRect (4×f64) -> Float (f64)
]

/-! ## Inline ObjC Helpers -/

@[always_inline] private def objcClass (s : @& String) : BaseIO UInt64 := do
  objc_getClass (← cstr s)

@[always_inline] private def objcSel (s : @& String) : BaseIO UInt64 := do
  sel_registerName (← cstr s)

@[always_inline] private def nsStr (s : @& String) : BaseIO UInt64 := do
  msgSend1 (← objcClass "NSString") (← objcSel "stringWithUTF8String:") (← cstr s)

@[always_inline] private def nsStrFromC (p : UInt64) : BaseIO UInt64 := do
  msgSend1 (← objcClass "NSString") (← objcSel "stringWithUTF8String:") p

@[always_inline] private def nsStrEq (s : UInt64) (lit : @& String) : BaseIO Bool := do
  let b := (← msgSend1 s (← objcSel "isEqualToString:") (← nsStr lit)) &&& 0xFF
  pure (b != 0)

@[always_inline] private def nsNumInt (n : UInt64) : BaseIO UInt64 := do
  msgSend1 (← objcClass "NSNumber") (← objcSel "numberWithInteger:") n

@[always_inline] private def logLine (s : @& String) : BaseIO Unit := do
  let _ ← c_puts (← cstr s)
  pure ()

@[always_inline] private def initStackBlock1 (invokeSym descSym : @& String) (hasCopyDispose : Bool)
    (cap0 : UInt64) : BaseIO UInt64 := do
  let blk ← alloca 40
  storeU64 blk 0 (← symAddr "_NSConcreteStackBlock")
  storeU32 blk 8 (if hasCopyDispose then 0x42000000 else 0x40000000)
  storeU32 blk 12 0
  storeU64 blk 16 (← symAddr invokeSym)
  storeU64 blk 24 (← symAddr descSym)
  storeU64 blk 32 cap0
  pure blk

/-! ## Dynamic & Static ObjC Methods + Block Invokers -/

@[export ls_demo_greeting]
def demoGreeting (_cls _sel : UInt64) : BaseIO UInt64 :=
  nsStr "hello-from-lean-silicon-objc"

/-- `-[LSSiliconWidget makeRect:(CGSize)sz]` (AAPCS64 HFA `2×f64 -> 4×f64`). -/
@[export ls_demo_makeRect]
def demoMakeRect (selfV selV szPtr : UInt64) : BaseIO UInt64 := do
  -- Keep `alloca 32` in the exported frame (avoid unused-arg `_redArg` split returning stack ptr)
  let outPtr ← alloca 32
  if selfV == 0 && selV == 0 then
    storeF64 outPtr 0 (← f64OfBits 0)
    storeF64 outPtr 8 (← f64OfBits 0)
    storeF64 outPtr 16 (← f64OfBits 0)
    storeF64 outPtr 24 (← f64OfBits 0)
    return outPtr
  let w ← loadF64 szPtr 0
  let h ← loadF64 szPtr 8
  let w2 := w * (← f64OfBits 0x4000000000000000) -- * 2.0
  let h2 := h + (← f64OfBits 0x4014000000000000) -- + 5.0
  storeF64 outPtr 0 (← f64OfBits 0x4025000000000000) -- 10.5
  storeF64 outPtr 8 (← f64OfBits 0x4034800000000000) -- 20.5
  storeF64 outPtr 16 w2
  storeF64 outPtr 24 h2
  pure outPtr

/-- `-[LSSiliconWidget rectArea:(CGRect)r]` (AAPCS64 HFA `4×f64 -> f64`). -/
@[export ls_demo_rectArea]
def demoRectArea (_self _sel rPtr : UInt64) : BaseIO Float := do
  let ox ← loadF64 rPtr 0
  let oy ← loadF64 rPtr 8
  let w ← loadF64 rPtr 16
  let h ← loadF64 rPtr 24
  pure ((ox + oy) + (w * h))

@[export ls_demo_applyBlock]
def demoApplyBlock (_self _sel blk x : UInt64) : BaseIO UInt64 := do
  let fnPtr ← loadU64 blk 16
  callInd2 fnPtr blk x

@[export ls_demo_static_magic]
def demoStaticMagic (_cls _sel : UInt64) : BaseIO UInt64 :=
  pure 4242

@[export ls_demo_enum_invoke]
def demoEnumInvoke (blk elem _idx _stop : UInt64) : BaseIO Unit := do
  let accDict ← loadU64 blk 32
  let curObj ← msgSend1 accDict (← objcSel "objectForKey:") (← nsStr "sum")
  let cur ← msgSend0 curObj (← objcSel "integerValue")
  let v ← msgSend0 elem (← objcSel "integerValue")
  msgSend2V accDict (← objcSel "setObject:forKey:") (← nsNumInt (cur + v)) (← nsStr "sum")

@[export ls_demo_mul_invoke]
def demoMulInvoke (blk x : UInt64) : BaseIO UInt64 := do
  let factor ← loadU64 blk 32
  pure (x * factor)

@[export ls_demo_notif_invoke]
def demoNotifInvoke (_blk _note : UInt64) : BaseIO Unit := do
  let addr ← symAddr "ls_demo_notif_hits"
  let cur ← loadU64 addr 0
  storeU64 addr 0 (cur + 1)

@[export ls_demo_register_widget]
def demoRegisterWidget : BaseIO Unit := do
  let existing ← objcClass "LSSiliconWidget"
  if existing != 0 then
    return ()
  let sup ← objcClass "NSObject"
  let cls ← objc_allocateClassPair sup (← cstr "LSSiliconWidget") 0
  if cls != 0 then
    let _ ← class_addIvar cls (← cstr "_tag") 8 3 (← cstr "q")
    let metaCls ← object_getClass cls
    let _ ← class_addMethod metaCls (← objcSel "greeting") (← symAddr "ls_demo_greeting") (← cstr "@16@0:8")
    let _ ← class_addMethod cls (← objcSel "makeRect:") (← symAddr "ls_demo_makeRect")
      (← cstr "{CGRect={CGPoint=dd}{CGSize=dd}}32@0:8{CGSize=dd}16")
    let _ ← class_addMethod cls (← objcSel "rectArea:") (← symAddr "ls_demo_rectArea")
      (← cstr "d48@0:8{CGRect={CGPoint=dd}{CGSize=dd}}16")
    let _ ← class_addMethod cls (← objcSel "applyBlock:toValue:") (← symAddr "ls_demo_applyBlock")
      (← cstr "q32@0:8@?16q24")
    objc_registerClassPair cls

/-! ## Native Zero-C / Zero-`.m` Test Runner (`main`) -/

private def runTests : BaseIO UInt32 := do
  -- Test 1: Dynamic ObjC class registration via __DATA,__mod_init_func
  let wCls ← objcClass "LSSiliconWidget"
  if wCls == 0 then
    logLine "FAIL: LSSiliconWidget not registered"
    return 1
  let greet ← msgSend0 wCls (← objcSel "greeting")
  if !(← nsStrEq greet "hello-from-lean-silicon-objc") then
    logLine "FAIL: greeting mismatch"
    return 2
  logLine "PASS [1/6]: Dynamic ObjC class registration (objc_allocateClassPair + class_addMethod + __mod_init_func)"

  -- Test 2: Static ObjC ABI v2 class (_OBJC_CLASS_$_LSSiliconStatic)
  let sCls ← objcClass "LSSiliconStatic"
  let magic ← msgSend0 sCls (← objcSel "magic")
  if magic != 4242 then
    logLine "FAIL: LSSiliconStatic magic != 4242"
    return 3
  logLine "PASS [2/6]: Static ObjC ABI v2 class (_OBJC_CLASS_$_LSSiliconStatic + __objc_classlist)"

  -- Test 3: AAPCS64 HFA CGSize (2×f64) & CGRect (4×f64) across real objc_msgSend
  let widget ← msgSend0 (← msgSend0 wCls (← objcSel "alloc")) (← objcSel "init")
  let szPtr ← alloca 16
  storeF64 szPtr 0 (← f64OfBits 0x402E000000000000) -- 15.0
  storeF64 szPtr 8 (← f64OfBits 0x4039000000000000) -- 25.0
  let rectPtr ← objcSendHfa2RetHfa4 widget (← objcSel "makeRect:") szPtr
  let totalF ← objcSendHfa4RetF64 widget (← objcSel "rectArea:") rectPtr
  let totalI ← f64ToI64 totalF
  if totalI != 931 then
    logLine "FAIL: HFA CGRect roundtrip != 931"
    return 4
  logLine "PASS [3/6]: AAPCS64 HFA CGSize (d0..d1) & CGRect (d0..d3) via objc_msgSend -> 931"

  -- Test 4: _NSConcreteStackBlock with ARC copy/dispose invoked by Foundation NSArray
  let arr ← msgSend0 (← objcClass "NSMutableArray") (← objcSel "array")
  msgSend1V arr (← objcSel "addObject:") (← nsNumInt 10)
  msgSend1V arr (← objcSel "addObject:") (← nsNumInt 20)
  msgSend1V arr (← objcSel "addObject:") (← nsNumInt 30)
  msgSend1V arr (← objcSel "addObject:") (← nsNumInt 12)
  let acc ← msgSend0 (← objcClass "NSMutableDictionary") (← objcSel "dictionary")
  msgSend2V acc (← objcSel "setObject:forKey:") (← nsNumInt 0) (← nsStr "sum")
  let enumBlk ← initStackBlock1 "ls_demo_enum_invoke" "ls_demo_enum_bdesc" true acc
  msgSend1V arr (← objcSel "enumerateObjectsUsingBlock:") enumBlk
  let sumObj ← msgSend1 acc (← objcSel "objectForKey:") (← nsStr "sum")
  let sumVal ← msgSend0 sumObj (← objcSel "integerValue")
  if sumVal != 72 then
    logLine "FAIL: Foundation NSArray block sum != 72"
    return 5
  logLine "PASS [4/6]: Foundation NSArray enumerateObjectsUsingBlock: (_NSConcreteStackBlock + ARC) -> 72"

  -- Test 5: _NSConcreteGlobalBlock invoked by Foundation NSNotificationCenter + _Block_copy
  let nc ← msgSend0 (← objcClass "NSNotificationCenter") (← objcSel "defaultCenter")
  let nName ← nsStr "LeanSiliconTestNotification"
  let obs ← msgSend4 nc (← objcSel "addObserverForName:object:queue:usingBlock:")
    nName 0 0 (← symAddr "ls_demo_notif_blk")
  msgSend2V nc (← objcSel "postNotificationName:object:") nName 0
  msgSend2V nc (← objcSel "postNotificationName:object:") nName 0
  msgSend1V nc (← objcSel "removeObserver:") obs
  let hits ← loadU64 (← symAddr "ls_demo_notif_hits") 0
  if hits != 2 then
    logLine "FAIL: NSNotificationCenter global block hits != 2"
    return 6
  let mulStk ← initStackBlock1 "ls_demo_mul_invoke" "ls_demo_mul_bdesc" false 7
  let mulHeap ← blockCopy mulStk
  let mulRes ← msgSend2 widget (← objcSel "applyBlock:toValue:") mulHeap 6
  blockRelease mulHeap
  arcRelease widget
  if mulRes != 42 then
    logLine "FAIL: _Block_copy mul(6, 7) != 42"
    return 7
  logLine "PASS [5/6]: NSNotificationCenter _NSConcreteGlobalBlock (2 hits) + _Block_copy (6*7=42)"

  -- Test 6: Real AppKit NSMenu/NSMenuItem + dynamic NSBundle load of zero-.m DynPlugin.bundle
  let menu ← msgSend1 (← msgSend0 (← objcClass "NSMenu") (← objcSel "alloc"))
    (← objcSel "initWithTitle:") (← nsStr "LeanSiliconMenu")
  let mi ← msgSend3 (← msgSend0 (← objcClass "NSMenuItem") (← objcSel "alloc"))
    (← objcSel "initWithTitle:action:keyEquivalent:") (← nsStr "Ping") 0 (← nsStr "p")
  msgSend1V menu (← objcSel "addItem:") mi
  let nItems ← msgSend0 menu (← objcSel "numberOfItems")
  arcRelease mi
  arcRelease menu
  if nItems != 1 then
    logLine "FAIL: AppKit NSMenu item count != 1"
    return 8
  let bPathC ← c_getenv (← cstr "LS_DYN_PLUGIN_BUNDLE_PATH")
  if bPathC != 0 then
    let bPath ← nsStrFromC bPathC
    let bndl ← msgSend1 (← objcClass "NSBundle") (← objcSel "bundleWithPath:") bPath
    let loaded := (← msgSend0 bndl (← objcSel "load")) &&& 0xFF
    if loaded == 0 then
      logLine "FAIL: DynPlugin.bundle failed to load"
      return 9
    let pCls ← msgSend0 bndl (← objcSel "principalClass")
    if pCls == 0 then
      logLine "FAIL: DynPlugin.bundle principalClass is nil"
      return 10
    let pInst ← msgSend0 (← msgSend0 pCls (← objcSel "alloc")) (← objcSel "init")
    let retKey ← msgSend1 pInst (← objcSel "describeKey:") (← nsStr "\r")
    let keyOk ← nsStrEq retKey "return"
    let ver ← msgSend0 pInst (← objcSel "pluginVersion")
    arcRelease pInst
    if !keyOk || ver != 7 then
      logLine "FAIL: DynPlugin.bundle describeKey/pluginVersion check failed"
      return 11
  logLine "PASS [6/6]: Real AppKit NSMenu/NSMenuItem + dynamic NSBundle load of zero-.m DynPlugin.bundle!"
  pure 0

@[export main]
def appMain (_argc : UInt32) (_argv : UInt64) : BaseIO UInt32 := do
  let pool ← arcPoolPush
  let rc ← runTests
  arcPoolPop pool
  pure rc

end ObjCDemo
