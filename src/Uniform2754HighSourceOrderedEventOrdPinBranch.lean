import Uniform2754HighSourceOrderedEventOrdPinFork
import Uniform2754HighSourceOrderedEventOrdForestJoint

/-! The incoming edge carries a single bearing charge for the entire
nonempty set of labels. The two outgoing edges split the remaining labels. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
open Finset ForestMass ForestJoint
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1300000

variable (R : ℕ → Finset Site) (b : ℕ → ℚ) (P : Finset Pin) (E : Field)

def branch (L : ForestJoint.Label) (t : ℕ) (x : Site) : PinFlow Pin :=
  let f := fun c => (⟨leg R P E L t x c⟩ : PinFlow Pin)
  f (step x false) * f (step x true)

theorem branch_coeff (L : ForestJoint.Label) (t : ℕ) (x : Site) (A : Finset Pin) :
    (branch R P E L t x).coeff A = ForestJoint.cost R P E L t x A :=
  (fork x (fun c => ⟨leg R P E L t x c⟩) A).symm

def through (p : Pin) (f : PinFlow Pin) : PinFlow Pin :=
  ⟨fun A => if A = ∅ ∨ p ∈ A then 0 else f.coeff A⟩

def marked (t : ℕ) (x : Site) : ℝ :=
  ((1 + b t : ℚ) ^ (if (t,sh x) ∈ P then 1 else 0) : ℚ)

/-- One of three possibilities occurs at a non-root child.
An empty edge costs one, an unmarked child must continue, and a
marked child consumes its own pin on the canonical incoming edge. -/
def incoming (t : ℕ) (x c : Site) (f : PinFlow Pin) : PinFlow Pin :=
  if c ∈ R (t+1) then 1 else
  1 + C (E t c) *
    ((if (t+1,c) ∈ P then 0 else through (t+1,c) f) +
     (if canonLeg (R t) P t x c then C (marked b P (t+1) c) * (X (t+1,c) * f) else 0))

theorem leg_succ (m t : ℕ) (x c : Site) :
    (⟨leg R P E (label R b P E (m+1)) t x c⟩ : PinFlow Pin) =
      incoming R b P E t x c (branch R P E (label R b P E m) (t+1) c) := by
  apply PinFlow.ext
  funext A
  change leg _ _ _ _ _ _ _ A = _
  by_cases h0 : A = ∅
  · subst A
    simp [leg,incoming,add_coeff,C_mul_coeff,one_coeff,apply_ite (fun f : PinFlow Pin =>
      f.coeff ∅),zero_coeff,X_mul_coeff,through]
  by_cases hr : c ∈ R (t+1)
  · simp [leg,label,incoming,h0,hr,one_coeff]
  simp only [incoming,if_neg hr,add_coeff,one_coeff,if_neg h0,zero_add,C_mul_coeff]
  by_cases hp : (t+1,c) ∈ A
  · by_cases hc : canonLeg (R t) P t x c
    · simp [leg,label,h0,hr,hp,hc,bond,marked,C_mul_coeff,X_mul_coeff,
        branch_coeff,apply_ite (fun f : PinFlow Pin => f.coeff A),zero_coeff,through]
    · simp [leg,h0,hp,hc,apply_ite (fun f : PinFlow Pin => f.coeff A),zero_coeff,through]
  · by_cases hP : (t+1,c) ∈ P <;> by_cases hc : canonLeg (R t) P t x c <;>
      simp [leg,label,h0,hr,hp,hP,hc,bond,C_mul_coeff,X_mul_coeff,zero_coeff,
        through,branch_coeff]

#print axioms leg_succ
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
