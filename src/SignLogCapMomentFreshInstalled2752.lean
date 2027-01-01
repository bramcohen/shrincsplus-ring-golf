import SignLogCapMomentFreshStagePrice2752
import SignLogCapMomentKeyTree2752

/-! FreshInstalled2752. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Finset BigOperators
noncomputable section
set_option autoImplicit false
open Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
namespace FreshCut
variable {D : Finset Query} (sk : SecretKey) {α : Type} (top : OracleComp HashSpec α) (m : Message)
  (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
  (mark0 : Message → (D → Option (BitVec 256)) → Mark)


variable {i : ℕ} {g g' : D → BitVec 256}
variable (hD : ∀ (i : ℕ) (g : D → BitVec 256), scanQuery sub sk i ((m,g) : Sample D) ∈ D)

theorem covered_of_run
    (cover : footprint (liftM (sub.run .sign (sk,m)) : OracleComp World _) ⊆ D) :
    Covered (D := D) sk m := by
  intro h r used
  apply cover
  apply Uniform2752.Asked.calls_subset_footprint (hashOf ((m,h) : Sample D))
    (sub.run .sign (sk,m)) r
  unfold Submission.run
  rw [Uniform2752.Asked.calls_bind]
  exact List.mem_append.mpr (Or.inl used)

theorem hfresh_installed (i : ℕ) (j : Level)
    (cover : footprint (liftM (sub.run .sign (sk,m)) : OracleComp World _) ⊆ D)
    (entry : ∀ h, liveAt sub sk (keyedView tree0 (Top.root Top.scanFull sk)) (keyedView mark0 (Top.root Top.scanFull sk)) i ((m,h) : Sample D) = some j →
      EntryGap sk (Top.root Top.scanFull sk) m tree0 mark0 h)
    (step : ∀ h, liveAt sub sk (keyedView tree0 (Top.root Top.scanFull sk)) (keyedView mark0 (Top.root Top.scanFull sk)) i ((m,h) : Sample D) = some j →
      StepGap sk (Top.root Top.scanFull sk) m tree0 mark0 h)
    (seed : ∀ g, liveAt sub sk (keyedView tree0 (Top.root Top.scanFull sk)) (keyedView mark0 (Top.root Top.scanFull sk)) i ((m, g) : Sample D) = some j →
      SeedSeen sk (Top.root Top.scanFull sk) m tree0 mark0 i g)
    (data : ∀ g, liveAt sub sk (keyedView tree0 (Top.root Top.scanFull sk)) (keyedView mark0 (Top.root Top.scanFull sk)) i ((m, g) : Sample D) = some j →
      ∀ w, AtWidth sk (Top.root Top.scanFull sk) m tree0 mark0 hD i j g w) :
    let t := actual sk (Top.root Top.scanFull sk) m tree0 mark0
    part sheet15Flow t i j .fresh ≤
      sheet15Flow.gain 2 * t.inner i j 2 + weight t i j * sheet15Flow.loss 2 j :=
  hfresh_of_stages sk (Top.root Top.scanFull sk) m tree0 mark0 hD i j
    (Top.root_scanFull_tree sk) (covered_of_run sk m cover) entry step seed data

#print axioms covered_of_run
#print axioms hfresh_installed

end FreshCut
end
end Alias29.U2752.LogCap.Price
