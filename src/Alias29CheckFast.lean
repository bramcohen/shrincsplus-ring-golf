import Alias29Host

/-! Use the original checked tree and terminal evaluations at the compact load
call sites. The loaded words still need a kernel proof of each Tree.test. -/
namespace Alias29.Integer.CheckFast
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 1400000

def finishTwoStagesFast (u q r : Nat) (U9 F9 : Nat → Nat) : Nat :=
  let f10 := uncached u q 9 U9 F9
  let g10 := fun k => broad u q 1 k (memo U9)
  runWith u q r (fun k => broad u q 0 k (memo g10)) (uncached u q 10 g10 f10)

private theorem uniform_eq_16 (u q d : Nat) (hd : d ≤ 9) :
    uniform u q d = uniform 16 q d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext k
    simp only [uniform, ih (by omega)]
    have hs : start u (10 - d) = start 16 (10 - d) := by
      unfold start
      have h1 : 10 - d ≠ 0 := by omega
      have h2 : 10 - d ≠ 1 := by omega
      simp [h1, h2]
    unfold broad
    rw [hs]

private theorem phase_eq_16 (u q d : Nat) (hd : d ≤ 9) :
    phase u q d = phase 16 q d := by
  cases d with
  | zero => rfl
  | succ d =>
    simp only [phase]
    have h1 : firstWidth u (10 - d) = 16 := by unfold firstWidth; simp [show ¬ (10 - d ≤ 1) by omega]
    have h2 : firstWidth u (11 - d) = 16 := by unfold firstWidth; simp [show ¬ (11 - d ≤ 1) by omega]
    have h3 : firstWidth 16 (10 - d) = 16 := by unfold firstWidth; simp [show ¬ (10 - d ≤ 1) by omega]
    have h4 : firstWidth 16 (11 - d) = 16 := by unfold firstWidth; simp [show ¬ (11 - d ≤ 1) by omega]
    rw [h1, h2, h3, h4]

theorem finishTwoStagesFast_eq (u q r : Nat) (U9 F9 : Nat → Nat)
    (hU : U9 = uniform u q 9) (hF : F9 = phase u q 9) :
    finishTwoStagesFast u q r U9 F9 = finishAt u q r := by
  let g10 := fun k => broad u q 1 k (memo U9)
  let f10 := uncached u q 9 U9 F9
  let g11 := fun k => broad u q 0 k (memo g10)
  let f11 := uncached u q 10 g10 f10
  have hG10 : g10 = uniform u q 10 := by
    funext k; unfold g10; rw [hU]; rfl
  have hF10 : f10 = phase u q 10 := by
    have hU' : U9 = uniform (firstWidth u (11 - 9)) q 9 :=
      hU.trans (uniform_eq_16 u q 9 (by omega))
    have hF' : F9 = phase (firstWidth u (11 - 9)) q 9 :=
      hF.trans (phase_eq_16 u q 9 (by omega))
    exact phaseNext u q 9 U9 F9 hU' hF'
  have hG11 : g11 = uniform u q 11 := by
    funext k; unfold g11; rw [hG10]; rfl
  have hF11 : f11 = phase u q 11 :=
    phaseNext u q 10 g10 f10 hG10 hF10
  rw [finishWith u q r g11 f11 hG11 hF11] <;> rfl

def mkV (u q d : Nat) (U : Nat → Nat) (data : List Tree) (idx : Nat) : Nat → Nat :=
  Tree.read (fun k => broad u q (10 - d) k (memo U)) (fetch data idx)

def mkC (u q d : Nat) (U F : Nat → Nat) (data : List Tree) (idx : Nat) : Nat → Nat :=
  Tree.read (uncached u q d U F) (fetch data idx)

theorem cv (u q d : Nat) (U : Nat → Nat) (data : List Tree) (idx : Nat)
    (hU : U = uniform u q d)
    (ht : Tree.test (fun k => broad u q (10 - d) k (memo U)) (fetch data idx) = true :=
      by decide +kernel) :
    mkV u q d U data idx = uniform u q (d + 1) :=
  cached _ _ _ ht (by rw [hU] <;> rfl)

theorem cc (u q d : Nat) (U F : Nat → Nat) (data : List Tree) (idx : Nat)
    (hU : U = uniform (firstWidth u (11 - d)) q d)
    (hF : F = phase (firstWidth u (11 - d)) q d)
    (ht : Tree.test (uncached u q d U F) (fetch data idx) = true := by
      apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;>
        decide +kernel) :
    mkC u q d U F data idx = phase u q (d + 1) :=
  cached _ _ _ ht (phaseNext u q d U F hU hF)

theorem finish2 (u q : Nat) (U9 F9 : Nat → Nat) {a b : Nat}
    (hU : U9 = uniform u q 9) (hF : F9 = phase u q 9)
    (h : finishTwoStagesFast u q 0 U9 F9 = a ∧ finishTwoStagesFast u q 16 U9 F9 = b := by decide +kernel) :
    finishAt u q 0 = a ∧ finishAt u q 16 = b := by
  rw [← finishTwoStagesFast_eq u q 0 U9 F9 hU hF, ← finishTwoStagesFast_eq u q 16 U9 F9 hU hF]
  exact h

#print axioms finishTwoStagesFast_eq
#print axioms cv
#print axioms cc
#print axioms finish2
end Alias29.Integer.CheckFast
