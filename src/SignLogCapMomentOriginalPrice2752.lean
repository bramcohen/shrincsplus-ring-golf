import SignAdaptiveMoment2752
import VerificationFixedHash
import SignLogCapMomentOriginalLaws2752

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

theorem sign_price_on_tables (done : images2752.Termination)
    (covers : ∀ m, footprint (liftM (images2752.run .sign (sk,m)) : OracleComp World _) ⊆ D)
    (tree : footprint (liftM (KeygenTie.plan.tree sk) : OracleComp World _) ⊆ D)
    (x : TableInputs sk tree0 mark0)
    (setup : SetupTrace images2752 sk KeygenTie.plan
      (traceOfMsg (onTables sk tree0 mark0)))
    (replay : ∀ m, Replay sheet15Flow (onTables sk tree0 mark0 m)) :
    (𝔼 m, images2752.signPrice sk m) ≤ (2 : ℝ)^16 :=
  sign_price_of_msg_traces (s := images2752) (signer := images2752)
    (b := KeygenTie.budgetOf (KeygenTie.tie sk)) (d := KeygenTie.plan) (sk := sk)
    sheet15Flow (onTables sk tree0 mark0)
    (KeygenTie.path_of_tie_at (KeygenTie.tie sk) rfl (KeygenTie.tie_hm sk))
    (KeygenTie.tie_fits sk) tree (KeygenTie.moment_2752 sk)
    covers setup (table_laws sk tree0 mark0 done covers x) replay (owner_tables sk tree0 mark0)

#print axioms sign_price_on_tables

end FreshCut
end
end Alias29.U2752.LogCap.Price
