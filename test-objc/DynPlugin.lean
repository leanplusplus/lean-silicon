/-!
  Generic standalone zero-`.m` / zero-`libleanrt` macOS AppKit `MH_BUNDLE` plugin compiled
  directly by `lean-silicon --arch arm64 --format macho64 --platform macos --minos 14.0
  --no-init --no-main --no-boxed compile-file` and linked via `xcrun ld -bundle`.

  Registers `LSSiliconPlugin : NSObject` at bundle load time via `__DATA,__mod_init_func`.
-/

namespace DynPlugin

@[extern "__ls_cstr"]      opaque cstr     (s : @& String) : BaseIO UInt64
@[extern "__ls_sym_addr"]  opaque symAddr  (sym : @& String) : BaseIO UInt64

@[extern "objc_getClass"]          opaque objc_getClass          (name : UInt64) : BaseIO UInt64
@[extern "sel_registerName"]       opaque sel_registerName       (name : UInt64) : BaseIO UInt64
@[extern "objc_allocateClassPair"] opaque objc_allocateClassPair (sup name extra : UInt64) : BaseIO UInt64
@[extern "class_addMethod"]        opaque class_addMethod        (cls sel imp types : UInt64) : BaseIO UInt8
@[extern "objc_registerClassPair"] opaque objc_registerClassPair (cls : UInt64) : BaseIO Unit
@[extern "objc_msgSend"]           opaque msgSend0               (recv sel : UInt64) : BaseIO UInt64
@[extern "objc_msgSend"]           opaque msgSend1               (recv sel a0 : UInt64) : BaseIO UInt64

def __ls_objc_imageinfo : Bool := true
def __ls_mod_inits : Array String := #["ls_plugin_register_class"]

@[always_inline] private def objcClass (s : @& String) : BaseIO UInt64 := do
  objc_getClass (← cstr s)

@[always_inline] private def objcSel (s : @& String) : BaseIO UInt64 := do
  sel_registerName (← cstr s)

@[always_inline] private def nsStr (s : @& String) : BaseIO UInt64 := do
  msgSend1 (← objcClass "NSString") (← objcSel "stringWithUTF8String:") (← cstr s)

/-- `-(NSString *)describeKey:(NSString *)key` -/
@[export ls_plugin_describeKey]
def describeKey (_self _sel key : UInt64) : BaseIO UInt64 := do
  let len ← msgSend0 key (← objcSel "length")
  if len != 1 then
    return key
  let ch := (← msgSend1 key (← objcSel "characterAtIndex:") 0) &&& 0xFFFF
  if ch == 0x0D then
    return (← nsStr "return")
  if ch == 0x1B then
    return (← nsStr "escape")
  pure key

/-- `-(NSInteger)pluginVersion` -/
@[export ls_plugin_version]
def pluginVersion (_self _sel : UInt64) : BaseIO UInt64 := pure 7

@[export ls_plugin_register_class]
def registerClass : BaseIO Unit := do
  let existing ← objcClass "LSSiliconPlugin"
  if existing != 0 then
    return ()
  let sup ← objcClass "NSObject"
  let cls ← objc_allocateClassPair sup (← cstr "LSSiliconPlugin") 0
  if cls != 0 then
    let _ ← class_addMethod cls (← objcSel "describeKey:") (← symAddr "ls_plugin_describeKey") (← cstr "@24@0:8@16")
    let _ ← class_addMethod cls (← objcSel "pluginVersion") (← symAddr "ls_plugin_version") (← cstr "q16@0:8")
    objc_registerClassPair cls

end DynPlugin
