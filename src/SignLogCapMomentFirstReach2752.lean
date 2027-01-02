import SignLogCapMomentFirstEntry2752
import SignLogCapMomentFirstTime2752
import SignLogCapMomentReach2752
import SignLogCapMomentTail2752

/-! FirstCutSetup2752. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open BigOperators
noncomputable section
set_option autoImplicit false
open Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

open Uniform2752.Asked (calls)
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
variable {D : Finset Query}

theorem first_segment_bound (sk : SecretKey)
    (ready : Sample D → ℕ → ℕ → MachineState → Prop) (x : Sample D)
    {b o : ℕ} (seg : FixedSegment image (hashOf x) (ready x 0 0) (entryOf sub sk x) b o) :
    fee0 sub sk ready x ≤ b := by
  obtain ⟨k,hb,last⟩ := seg.reach
  change runBlocks sub sk x k ≤ b at hb
  have mono := runBlocks_mono sub sk x
  have full : fee0 sub sk ready x ≤ runBlocks sub sk x CYCLE_LIMIT :=
    Cuts.first_charge_le_end (ready x) (runOpen sub sk x) (runState sub sk x)
      CYCLE_LIMIT _ mono
  by_cases hk : k < CYCLE_LIMIT
  · rcases last with ⟨hu,hr⟩ | halt
    · exact (Cuts.first_charge_le_ready (ready x) (runOpen sub sk x)
        (runState sub sk x) CYCLE_LIMIT _ mono hk hu hr).trans hb
    · have eq := runAt_stable sk (x := x) (t := k) halt hk.le
      unfold runBlocks at full
      rw [eq] at full
      exact full.trans hb
  · exact full.trans ((mono (Nat.le_of_not_gt hk)).trans hb)

theorem first_blocks (sk : SecretKey) (x : Sample D) :
    fee0 sub sk (readyOf sub sk (treeK sk) (markK sk)) x ≤
      380723 + listBlocks (calls (hashOf x)
        (Top.fullPass (Top.triples (evalWithAnswerFn (hashOf x) (Top.leaves sk))))) + 1 := by
  obtain ⟨_,seg⟩ := initial_segment sk x
  rw [← root_blocks_eq_listBlocks,compBlocks_eq_listBlocks]
  exact first_segment_bound sk _ x seg

#print axioms first_segment_bound
#print axioms first_blocks

end
end Alias29.U2752.LogCap.Price
