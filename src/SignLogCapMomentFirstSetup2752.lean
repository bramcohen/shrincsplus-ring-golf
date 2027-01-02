import SignAdaptiveMoment2752
import SignLogCapMomentFirstReach2752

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

theorem setup_keyed (sk : SecretKey) (inner : ℕ → Level → Fin 3 → ℝ) :
    SetupTrace images2752 sk KeygenTie.plan
      (sampleTrace (D := D) sub sk (treeK sk) (markK sk) inner) := by
  let r := readyOf (D := D) sub sk (treeK sk) (markK sk)
  refine setupTrace_of_segments (fee0 sub sk r) (stepFee sub sk r)
    (live0 sub sk r) (nextLive sub sk r) (kindAt sub sk (treeK sk) (markK sk))
    inner ?_ (fun _ => 380723) (fun _ => 1)
    (fun x => calls (hashOf x)
      (Top.fullPass (Top.triples (evalWithAnswerFn (hashOf x) (Top.leaves sk)))))
    (first_blocks sk) (fun _ => le_rfl) (fun _ => rfl) (fun _ => le_rfl)
    (fun x => Cuts.first_level (r x) (runOpen sub sk x) (runState sub sk x) CYCLE_LIMIT)
    (trace_guard sub sk r) (dominates_7_8_3_5 sub sk r)
  intro x
  rw [treeCost,KeygenTie.model,compBlocks_map]

#print axioms setup_keyed

end
end Alias29.U2752.LogCap.Price
