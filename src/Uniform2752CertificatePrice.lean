import SignLogCapMomentLift2752
import SignAdaptiveMoment2752

/-! Per-key inputs of the price premise of Uniform2752Certificate2752. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

/-- CERT.3.2.ASM with the installed key path, fit and key moment. -/
theorem certificate_price (D : SecretKey → Finset Query) (p : SecretKey → Sheet)
    (t : ∀ sk, Message → Trace (D sk → BitVec 256))
    (cover : ∀ sk, footprint (liftM (KeygenTie.plan.tree sk) : OracleComp World _) ⊆ D sk)
    (covers : ∀ sk m, footprint (liftM (images2752.run .sign (sk, m)) : OracleComp World _) ⊆ D sk)
    (setup : ∀ sk, SetupTrace images2752 sk KeygenTie.plan (traceOfMsg (t sk)))
    (laws : ∀ sk m, StageLaws (p sk) (t sk m))
    (replay : ∀ sk m, Replay (p sk) (t sk m))
    (owner : ∀ sk m, OwnerCost (p sk) (t sk m)) :
    ∀ sk : SecretKey, (𝔼 m, images2752.signPrice sk m) ≤ (2 : ℝ) ^ 16 := by
  intro sk
  exact sign_price_of_msg_traces (s := images2752) (signer := images2752)
    (b := KeygenTie.budgetOf (KeygenTie.tie sk)) (d := KeygenTie.plan) (sk := sk)
    (p sk) (t sk) (KeygenTie.path_of_tie_at (KeygenTie.tie sk) rfl (KeygenTie.tie_hm sk))
    (KeygenTie.tie_fits sk) (cover sk) (KeygenTie.moment_2752 sk) (covers sk)
    (setup sk) (laws sk) (replay sk) (owner sk)

#print axioms certificate_price
end
end Alias29.U2752.LogCap.Price
