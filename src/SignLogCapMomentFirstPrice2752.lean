import SignLogCapMomentFirstSetup2752
import SignLogCapMomentOriginalPrice2752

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

open scoped BigOperators
namespace FreshCut
variable (sk : SecretKey)

theorem keyed_setup_tables :
    SetupTrace images2752 sk KeygenTie.plan
      (traceOfMsg (D := D) (onTables sk (treeF sk) (markF sk))) :=
  setup_keyed (D := D) sk (traceOfMsg (D := D) (onTables sk (treeF sk) (markF sk))).inner

theorem sign_price_keyed (done : images2752.Termination)
    (covers : ∀ m, footprint (liftM (images2752.run .sign (sk,m)) : OracleComp World _) ⊆ D)
    (tree : footprint (liftM (KeygenTie.plan.tree sk) : OracleComp World _) ⊆ D)
    (x : TableInputs sk (treeF sk) (markF sk))
    (replay : ∀ m, Replay sheet15Flow (onTables sk (treeF sk) (markF sk) m)) :
    (𝔼 m, images2752.signPrice sk m) ≤ (2 : ℝ)^16 :=
  sign_price_on_tables sk (treeF sk) (markF sk) done covers tree x
    (keyed_setup_tables sk) replay

#print axioms keyed_setup_tables
#print axioms sign_price_keyed

end FreshCut
end
end Alias29.U2752.LogCap.Price
