import SignAdaptiveMoment2752
import SignLogCapMomentScanDomain2752

/-! FreshScanDomain2752. -/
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

open scoped BigOperators
variable (sk : SecretKey)

variable (tree0 : Message → (scanDomain sk → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (scanDomain sk → Option (BitVec 256)) → Mark)

abbrev atMessage (m : Message) := actual sk (Top.root Top.scanFull sk) m tree0 mark0

theorem frozen_message (m : Message) (i : ℕ) (h : scanDomain sk → BitVec 256)
    (halt : (atMessage sk tree0 mark0 m).live i h = none) :
    quote sheet15Flow (atMessage sk tree0 mark0 m) (i+1) h ≤
      quote sheet15Flow (atMessage sk tree0 mark0 m) i h := by
  let T := keyedView tree0 (Top.root Top.scanFull sk)
  let U := keyedView mark0 (Top.root Top.scanFull sk)
  let ready := readyOf sub sk T U
  exact frozen_of_segments sheet15Flow (fee0 sub sk ready) (stepFee sub sk ready)
    (live0 sub sk ready) (nextLive sub sk ready) (kindAt sub sk T U)
    (atMessage sk tree0 mark0 m).inner i (m,h) halt

theorem owner_message (m : Message) :
    OwnerCost sheet15Flow (atMessage sk tree0 mark0 m) :=
  let t := atMessage sk tree0 mark0 m
  ownerCost_sheetInner sheet15Flow t.fee t.live t.kind

#print axioms frozen_message
#print axioms owner_message

end FreshCut
end
end Alias29.U2752.LogCap.Price
