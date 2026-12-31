import Alias29ContactsOccurrence
import Alias29ContactsTwo
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 8500
variable (k : Fin 3) {n : ℕ} (a : Bucket n) (r : Ticket)
def firstFrame (i : ℕ) : FrameOf :=
 ⟨Sibling (Event.path k r) i,!(Event.path k r).dir i⟩
theorem needTriple {i : ℕ} (h : deepAt i k n a r) : 3 ≤ n := by
 by_contra e
 have l : Fintype.card (Fin n) ≤ 2 := by rw [Fintype.card_fin];omega
 have m := h.2.2.1
 have d := (h.1.1 i h.2.1).resolve_right (fun w => m (Or.inr w))
 exact h.2.2.2.1 (twoSupply _ l d (fun w => m (Or.inl w)))
theorem firstCone {i : ℕ} (h : deepAt i k n a r) (j : ℕ) (hj : j ≤ 45-i)
  (z : ℤ) (lo : 0 ≤ z) (hi : z < size j) :
  let f := firstFrame k r i
  let p := Event.tapes k a
  f.blocked p (i+1) j z ∨ f.openSite p (i+1) (45-i) j z := by
 have m := h.2.2.1
 have d := (h.1.1 i h.2.1).resolve_right (fun w => m (Or.inr w))
 exact FrameOf.frontier (firstFrame k r i) _ _ d (fun w => m (Or.inl w)) j hj z lo hi
def completeAt (i j : ℕ) : Prop := ∀ z, 0 ≤ z → z < size j →
 (firstFrame k r i).blocked (Event.tapes k a) (i+1) j z
def fullAt (i : ℕ) : Occurrence := fun k n a r =>
 deepAt i k n a r ∧ completeAt k a r i (min 11 (45-i))
#print axioms needTriple
end
end Short2755.Primary.RootGame.Alias29.Reentry
