import Alias29Cycles
import Std
namespace Alias29.U2752
structure VerifyPlan where
 digits : Fin 4 → Nat
 doubled : Fin 4 → Bool
namespace VerifyPlan
def digitSum (p : VerifyPlan) := p.digits 0 + p.digits 1 + p.digits 2 + p.digits 3
def leaf (p : VerifyPlan) (i : Fin 4) := if p.doubled i then 2 else 1
def singles (p : VerifyPlan) :=
 [p.doubled 0, p.doubled 1, p.doubled 2, p.doubled 3].count false
def short (i : Fin 4) (index : Nat) : Nat := if 2 * Cycles.deep i.val ≤ index then 1 else 0
def root (col row : Nat) :=
 if col < 960 then (if row < 312 then 4 else 5) else (if row < 312 then 5 else 6)
def blocks (p : VerifyPlan) :=
 1 + Cycles.ring + 41 + p.digitSum + p.leaf 0 + p.leaf 1 + p.leaf 2 + p.leaf 3 + 3
theorem accounting (p : VerifyPlan) : p.blocks + p.singles = 597 + p.digitSum := by
 have h : ∀ a b c d : Bool,
  (if a then 2 else 1) + (if b then 2 else 1) + (if c then 2 else 1) +
  (if d then 2 else 1) + [a,b,c,d].count false = 8 := by decide +kernel
 have := h (p.doubled 0) (p.doubled 1) (p.doubled 2) (p.doubled 3)
 unfold blocks singles leaf Cycles.ring
 omega
theorem fits_iff (p : VerifyPlan) :
  p.blocks ≤ 2257 ↔ p.digitSum ≤ 1660 + p.singles := by
 have := p.accounting
 omega
def maskBit (mask : Nat) (i : Fin 4) : Bool :=
 (BitVec.ofNat 64 mask >>> ((BitVec.ofNat 64 i.val).toNat % 64)) &&& 1#64 == 1#64
def fallback : VerifyPlan :=
 ⟨fun i => [436,396,434,397].getD i 0, maskBit 6⟩
#print axioms accounting
#print axioms fits_iff
end VerifyPlan
end Alias29.U2752
