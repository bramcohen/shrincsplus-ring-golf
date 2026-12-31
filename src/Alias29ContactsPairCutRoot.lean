import Alias29ContactsPairCut
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Cut
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 10000
variable {H : Type} [Fintype H] [DecidableEq H] {b : ℕ} {k : Fin 3}
 {z : Core k} {F : Fee H} {Y : Bill H}
theorem initial (K : Finset H) : Restrict 0 (rootGroup K) := by
 constructor
 · intro j;unfold rootGroup;split <;> trivial
 intro j l _ _ h
 unfold rootGroup at h
 split at h <;> exact (h rfl).elim
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Cut
