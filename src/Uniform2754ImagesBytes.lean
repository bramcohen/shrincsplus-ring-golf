import Uniform2754ImagesRadix
namespace Alias29.U2754.Images.Format
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 24000

def fields := front ++ tail
def octets := List.replicate 2754 256
private theorem sizeOfDigits (n : Nat) : (List.replicate n 256).prod = 256^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.prod_cons,ih,Nat.pow_succ,Nat.mul_comm]
theorem capacity : fields.prod ≤ octets.prod := by
  rw [fields,List.prod_append,octets,sizeOfDigits]
  exact minimal.2
attribute [local irreducible] fields octets

def encode (x : Digits fields) : Digits octets :=
  split octets ⟨join fields x,Nat.lt_of_lt_of_le (fits fields x) capacity⟩

def decode (b : Digits octets) : Option (Digits fields) :=
  if h : join octets b < fields.prod then some (split fields ⟨join octets b,h⟩) else none

theorem parsed (x : Digits fields) : decode (encode x) = some x := by
  have e : join octets (encode x) = join fields x := exactValue octets _
  unfold decode
  simp only [e,dif_pos (fits fields x),inverse]

theorem canonical (b : Digits octets) (x : Digits fields) :
    decode b = some x ↔ encode x = b := by
  constructor
  · unfold decode
    split
    next h =>
      intro eq
      cases Option.some.inj eq
      unfold encode
      exact (congrArg (split octets) (Fin.ext (exactValue fields _))).trans (inverse octets b)
    next => intro e;cases e
  · rintro rfl
    exact parsed x

theorem rejected (b : Digits octets) :
    decode b = none ↔ fields.prod ≤ join octets b := by
  unfold decode
  split <;> simp_all
#print axioms parsed
#print axioms canonical
#print axioms rejected
end Alias29.U2754.Images.Format
