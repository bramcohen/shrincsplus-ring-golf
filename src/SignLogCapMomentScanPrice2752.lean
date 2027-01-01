import SignAdaptiveMoment2752
import SignLogCapMomentScanLaws2752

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

theorem sign_price_on_scan_domain (x : ScanInputs sk tree0 mark0)
    (setup : SetupTrace images2752 sk KeygenTie.plan
      (traceOfMsg (atMessage sk tree0 mark0)))
    (replay : ∀ m, Replay sheet15Flow (atMessage sk tree0 mark0 m)) :
    (𝔼 m, images2752.signPrice sk m) ≤ (2 : ℝ)^16 :=
  sign_price_of_msg_traces (s := images2752) (signer := images2752)
    (b := KeygenTie.budgetOf (KeygenTie.tie sk)) (d := KeygenTie.plan) (sk := sk)
    sheet15Flow (atMessage sk tree0 mark0)
    (KeygenTie.path_of_tie_at (KeygenTie.tie sk) rfl (KeygenTie.tie_hm sk))
    (KeygenTie.tie_fits sk) (tree_cover sk) (KeygenTie.moment_2752 sk)
    (sign_cover sk) setup (scan_laws sk tree0 mark0 x) replay (owner_message sk tree0 mark0)

#print axioms sign_price_on_scan_domain

end FreshCut
end
end Alias29.U2752.LogCap.Price
