import RootDigest
namespace Placement.Decode
open ShrincsGolfCandidate.CodeW Finset Alt131
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 5000
variable {U n r D : ℕ} (cfg : Config U n r D)
abbrev Draw := Packet × Fiber
theorem projected {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (f : A → ℚ) :
  umean (A × B) (fun x => f x.1) = umean A f := by
 rw [umean_prod]
 simp only [umean_const]
end Placement.Decode
