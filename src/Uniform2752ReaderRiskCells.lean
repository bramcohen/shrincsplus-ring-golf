import Uniform2752ReaderRiskRestore
import Uniform2752ReaderRiskApply

/-! Realize the comparison hypotheses on a product of raw replies.
The fixed-side class must be invariant under edits at the chosen
two indices only. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.MenuRisk
open Finset
open Uniform2754.Menu (Answer Label label mass)
open Short2755.Windows (floorQ)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 2000

variable {X K : Type} [DecidableEq K]

abbrev Sample (X K : Type) := X × (K → Answer)

def Stable (s : Finset (Sample X K)) (i j : K) : Prop :=
  ∀ z ∈ s, ∀ t : K → Answer, (∀ k, k ≠ i → k ≠ j → t k = z.2 k) → (z.1,t) ∈ s

theorem Stable.pair {s : Finset (Sample X K)} {i j : K} (h : Stable s i j) (ne : i ≠ j) :
    JointLaw s (fun z => (label (z.2 i),label (z.2 j))) mass mass := by
  let put := fun (z : Sample X K) (a : Answer × Answer) =>
    (z.1,Function.update (Function.update z.2 i a.1) j a.2)
  refine restore s (fun z => (z.2 i,z.2 j)) put ?_ ?_ ?_
  · intro z hz a
    apply h z hz
    intro k hi hj
    simp [hi,hj]
  · intro z _ a
    simp [put,ne]
  · intro z _ a
    refine Prod.ext rfl ?_
    funext k
    by_cases hi : k = i
    · subst k
      simp [put,ne]
    by_cases hj : k = j
    · subst k
      simp [put]
    simp [put,hi,hj]

variable {A : Type} [Fintype A] [DecidableEq A]

theorem Stable.comparison {s : Finset (Sample X K)} {i j : K} (h : Stable s i j)
    (ne : i ≠ j) (event : Sample X K → Prop) (L R : Label → A) (F : A → Label)
    (agree : ∀ z ∈ s,
      let x := L (label (z.2 i))
      let y := R (label (z.2 j))
      event z ↔ x ≠ y ∧ F x = F y)
    (cap : weight (imageMass mass L) (imageMass mass R)
      (fun a => a.1 ≠ a.2 ∧ F a.1 = F a.2) ≤ floorQ) :
    Comparison s event := by
  exact .mapped _ _ _ F ((h.pair ne).map L R) agree cap

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.MenuRisk
