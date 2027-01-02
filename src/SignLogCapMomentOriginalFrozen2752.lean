import SignAdaptiveMoment2752
import VerificationFixedHash
import SignLogCapMomentLivePrice2752

/-! FreshOriginalPrice2752. -/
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
variable {D : Finset Query} (sk : SecretKey)
  (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
  (mark0 : Message → (D → Option (BitVec 256)) → Mark)

open scoped BigOperators


theorem closed_at_limit (done : images2752.Termination) (m : Message)
    (g : D → BitVec 256) :
    ¬ runOpen sub sk ((m,g) : Sample D) CYCLE_LIMIT := by
  have bound := done (extend D ∅ g) .sign (sk,m)
  rw [images2752.run_cycles] at bound
  intro hu
  change (evalWithAnswerFn (extend D ∅ g) (Riscv.execute (images2752.image .sign)
    CYCLE_LIMIT (initialState images2752 .sign (sk,m)))).exit = .unfinished at hu
  exact (not_le_of_gt bound) (execute_unfinished_steps_le _ (extend D ∅ g) _ _ hu)

#print axioms closed_at_limit

abbrev onTables (m : Message) := actual sk (Top.root Top.scanFull sk) m tree0 mark0

theorem frozen_tables (m : Message) (i : ℕ) (h : D → BitVec 256)
    (halt : (onTables sk tree0 mark0 m).live i h = none) :
    quote sheet15Flow (onTables sk tree0 mark0 m) (i+1) h ≤
      quote sheet15Flow (onTables sk tree0 mark0 m) i h := by
  let T := keyedView tree0 (Top.root Top.scanFull sk)
  let U := keyedView mark0 (Top.root Top.scanFull sk)
  let ready := readyOf sub sk T U
  exact frozen_of_segments sheet15Flow (fee0 sub sk ready) (stepFee sub sk ready)
    (live0 sub sk ready) (nextLive sub sk ready) (kindAt sub sk T U)
    (onTables sk tree0 mark0 m).inner i (m,h) halt

theorem owner_tables (m : Message) :
    OwnerCost sheet15Flow (onTables sk tree0 mark0 m) :=
  let t := onTables sk tree0 mark0 m
  ownerCost_sheetInner sheet15Flow t.fee t.live t.kind

#print axioms frozen_tables
#print axioms owner_tables

end FreshCut
end
end Alias29.U2752.LogCap.Price
