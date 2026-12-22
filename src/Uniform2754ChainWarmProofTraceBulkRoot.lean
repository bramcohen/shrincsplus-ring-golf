import Uniform2754ChainWarmProofTraceBulkLayer
import Uniform2754ChainWarmProofTraceBulkAge
namespace WarmCore.Intake.Light.Bulk
open Token
def rootGross (s : Setup) (k : Nat) :=
  accumulate (fun i => accumulate (fun F => eligible (s.state 0) k i 0 0 F 0 0) 2) (s.q-k+1)

theorem rootGross_eq (s : Setup) : gross (eligible (s.state 0)) s.q = rootGross s := by
  funext k
  unfold gross rootGross
  apply acc_congr; intro i _
  symm
  have aux (f : Nat → Nat) (n : Nat) (h : ∀ j, 1 ≤ j → j < n+1 → f j = 0) :
      f 0 = accumulate f (n+1) := by
    rw [←WarmCore.Intake.Light.Stream.acc_cut f _ 1 (by omega) h,accumulate,accumulate,Nat.zero_add]
  have e (k i g c F G C : Nat) (hg : 0 < g ∨ 0 < c) :
      eligible (s.state 0) k i g c F G C = 0 := by
    rcases hg with hg|hc
    · simp [eligible,Setup.state,root,Flow.start,show g ≠ 0 by omega]
    · simp [eligible,Setup.state,root,Flow.start,show c ≠ 0 by omega]
  rw [←aux _ (s.q-k-i),←aux _ (s.q-k-i-0)]
  · apply acc_congr; intro F _
    simp [accumulate]
  · intro j hj _
    repeat' first | apply WarmCore.Intake.Light.Stream.accZero | intro
    exact e _ _ _ _ _ _ _ (by omega)
  · intro j hj _
    repeat' first | apply WarmCore.Intake.Light.Stream.accZero | intro
    exact e _ _ _ _ _ _ _ (by omega)
#print axioms rootGross_eq
end WarmCore.Intake.Light.Bulk
