import Close
import Whole
import Alt131
import Digest
namespace Placement.Decode
open ShrincsGolfCandidate.CodeW Finset Alt131
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
abbrev Words := Fin 15 → Fin 255
abbrev Packet := Fin (2^52) × Fin (255^15)
structure Config (U n r D : ℕ) : Prop where
 owner : D * U = 64
 path : n * (2^r * (4 * 8)) = 2^46
 active : (U=16 ∧ n=128 ∧ r=34) ∨ (U=32 ∧ n=64 ∧ r=35)
variable {U n r D : ℕ}
theorem average {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℚ) :
  umean A (fun a => f (e a)) = umean B f := by
 unfold umean
 rw [e.sum_comp f,Fintype.card_congr e]
end Placement.Decode
