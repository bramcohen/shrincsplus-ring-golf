import Uniform2754ImagesSignature
namespace Alias29.U2754.Images.Format
set_option maxRecDepth 12000
set_option exponentiation.threshold 24000
abbrev Bytes := Fin 2754 → Fin 256
def arrayCode : Codec Bytes (Digits octets) := common 256 2754
attribute [local irreducible] arrayCode fields octets
def emit (x : Sig) : Bytes := arrayCode.get (serialize x)
def readBytes (x : Bytes) := parse (arrayCode.put x)
theorem roundTrip (s : Sig) : readBytes (emit s) = some s := by
  rw [readBytes,emit,arrayCode.write,recover]
theorem onlyBytes (b : Bytes) (s : Sig) : readBytes b = some s ↔ emit s = b := by
  rw [readBytes,unique]
  constructor
  · intro h
    rw [emit,h,arrayCode.read]
  · rintro rfl
    rw [emit,arrayCode.write]
theorem refuse (b : Bytes) : readBytes b = none ↔
    fields.prod ≤ join octets (arrayCode.put b) := invalid _
#print axioms roundTrip
#print axioms onlyBytes
#print axioms refuse
end Alias29.U2754.Images.Format
