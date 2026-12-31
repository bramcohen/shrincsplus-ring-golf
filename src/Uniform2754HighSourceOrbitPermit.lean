import Uniform2754HighSourceOrbitArtificial
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000
variable {n m : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket)
def siteEligible (v : Slot) := 8≤v.t ∧ v.t≤44 ∧ target k y v
structure Permit (n m : ℕ) where
 plan : Schedule n m
 valid : ∀ T : Finset (Fin n),T.card=m → ∀ l,∀ j ∈ T,siteEligible k y (plan T l j)
structure Stages (n m : ℕ) where
 same : Permit k y n m
 absent : Permit k y n m
 used : Fin m → Permit k y n (m-1)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
