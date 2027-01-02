import SignLogCapMomentScanBoundary2752
import SignLogCapMomentFreshInstalled2752
import SignLogCapMomentSeedLive2752

/-! FreshLiveScan2752. -/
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

theorem live_coordinate {j : Level}
    (cov : Covered (D := D) sk m)
    (hl : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j)
    (terminal : ¬ runOpen sub sk ((m,g) : Sample D) CYCLE_LIMIT) :
    scanQuery sub sk i ((m,g) : Sample D) ∈ D := by
  have before := liveScan_fits_of_terminal sk (keyedView tree0 top) (keyedView mark0 top) m g hl terminal
  have seen := (liveScan_boundary sk (keyedView tree0 top) (keyedView mark0 top) m g hl).1
  exact cov g _ ((calls_execute_mono (hashOf ((m,g) : Sample D)) (sub.image .sign)
    (entryOf sub sk ((m,g) : Sample D)) before.le).subset seen)

theorem scan_cost {j : Level} (st : StageTimes D)
    (hl : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j)
    (time : (st.tScan g).val = cutTime sub sk (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top)) i ((m, g) : Sample D) + 13) :
    runBlocks sub sk ((m,g) : Sample D) (st.tScan g).val ≤
      feeAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m,g) : Sample D) + 1 := by
  rw [time]
  exact (liveScan_boundary sk (keyedView tree0 top) (keyedView mark0 top) m g hl).2.2.le

theorem live_update_iff {j : Level} (hl : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j)
    (seed : SeedSeen sk top m tree0 mark0 i g)
    (run : Alias29.U2752.TreeQuery.Tree top)
    (entry : ∀ h, liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m,h) : Sample D) = some j →
      EntryGap sk top m tree0 mark0 h)
    (step : ∀ h, liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m,h) : Sample D) = some j →
      StepGap sk top m tree0 mark0 h)
    (q : D) (hq : (q : Query) = scanQuery sub sk i ((m,g) : Sample D))
    (h : D → BitVec 256) (a : BitVec 256) :
    view sk top m tree0 mark0 i h = view sk top m tree0 mark0 i g ↔
      view sk top m tree0 mark0 i (Function.update h q a) =
        view sk top m tree0 mark0 i g := by
  rw [view_iff_kap hl seed,view_iff_kap hl seed]
  have forward : ∀ x, kap sk top m tree0 mark0 i x = kap sk top m tree0 mark0 i g →
      ∀ b, kap sk top m tree0 mark0 i (Function.update x q b) = kap sk top m tree0 mark0 i g := by
    intro x k b
    have l := (liveAt_class k).trans hl
    have eq : (q : Query) = scanQuery sub sk i ((m,x) : Sample D) :=
      hq.trans (scanQuery_class k).symm
    refine (kap_update sk top m tree0 mark0 q eq ?_ ?_ b).trans k
    · rw [eq]
      exact hunread_of_gaps (entry x l) (step x l) l
    · rw [eq]
      exact hkey_of_tree sk run m i x
  refine ⟨fun k => forward h k a,?_⟩
  intro k
  have back := forward _ k (h q)
  rw [Function.update_idem,Function.update_eq_self] at back
  exact back

#print axioms live_coordinate
#print axioms scan_cost
#print axioms live_update_iff

end FreshCut
end
end Alias29.U2752.LogCap.Price
