import Uniform2754LightFixedInputs
import Uniform2754LightPooledFixed
import Uniform2754LightNumericAgreement

/-! UNTESTED. Each width uses twelve base entries, twenty-four hit counts
and six or seven positive-stage amounts. The fixed pooled bank is shared. -/
namespace Uniform2754.LightNumericBill

abbrev Payload := Fin 3 → Nat → Nat

def bankWeight (w : Fin 3 → Nat × Nat) (q : Nat) (i : Fin 3) :=
  ((w i).1 * Uniform2754.LightPooledFixed.pooledFixed i.val q, (w i).2)

def readBill (w : Fin 3 → Nat × Nat) (q : Nat) (v : Payload) : Inputs :=
  fixedInputs (bankWeight w q) (fun i g j => v i (2*g+j))
    (fun i j => v i (12+j)) (fun b i => v i (35+b))

def packBill (A : Inputs) : Payload := fun i n =>
  if n < 12 then A.base i (n/2) (n%2)
  else if n < 36 then A.hits i (n-12) else A.amount (n-35) i

theorem readBill_agree (w : Fin 3 → Nat × Nat) (q : Nat) (v : Payload)
    (weight : Fin 3 → Nat × Nat) (base : Fin 3 → Nat → Nat → Nat)
    (hits : Fin 3 → Nat → Nat) (amount : Nat → Fin 3 → Nat)
    (hw : ∀ i, bankWeight w q i = weight i)
    (hv : ∀ i, ∀ n < (if q = 3 then 42 else 43),
      v i n = packBill (fixedInputs weight base hits amount) i n) :
    Agree q (readBill w q v) (fixedInputs weight base hits amount) := by
  refine ⟨fun _ => rfl, hw, ?_, ?_, fun _ _ => rfl, fun _ _ _ _ => rfl, ?_⟩
  · intro i g hg j hj
    change v i (2*g+j) = base i g j
    rw [hv i (2*g+j) (by split <;> omega), packBill, if_pos (by omega),
      show (2*g+j)/2 = g by omega, show (2*g+j)%2 = j by omega] <;> rfl
  · intro i j hj
    change v i (12+j) = hits i j
    rw [hv i (12+j) (by split <;> omega), packBill, if_neg (by omega), if_pos (by omega),
      show 12+j-12 = j by omega] <;> rfl
  · intro b lo hi i
    have lt : 35+b < (if q = 3 then 42 else 43) := by
      by_cases h : q = 3 <;> simp [h] at hi ⊢ <;> omega
    change v i (35+b) = amount b i
    rw [hv i _ lt, packBill, if_neg (by omega), if_neg (by omega),
      show 35+b-35 = b by omega] <;> rfl

#print axioms readBill_agree
end Uniform2754.LightNumericBill
