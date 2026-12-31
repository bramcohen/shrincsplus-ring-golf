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
theorem needPair (h : shallow k n a r) : 2 ≤ n := by
  obtain ⟨_,⟨i,l,e⟩,q⟩ := h
  obtain ⟨j,d,m,_⟩ := immediateLabels _ _ e ((q i l).resolve_left e)
  have := j.isLt
  have := d.isLt
  by_contra z
  exact m (Fin.ext (by omega))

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

theorem fullHorizon {i : ℕ} (h : deepAt i k n a r) :
    completeAt k a r i (45-i) := by
  intro z l u
  rcases firstCone k a r h _ le_rfl z l u with e|⟨y,_,j,v⟩
  · exact e
  rw [Nat.sub_self] at j
  exact (v j).elim

def gapAt (i : ℕ) : Occurrence := fun k n a r =>
  deepAt i k n a r ∧ ¬completeAt k a r i (min 11 (45-i))
def fullAt (i : ℕ) : Occurrence := fun k n a r =>
  deepAt i k n a r ∧ completeAt k a r i (min 11 (45-i))

theorem gapWitness {i : ℕ} (g : gapAt i k n a r) :
    i < 34 ∧ ∃ z, 0 ≤ z ∧ z < size 11 ∧
      ¬(firstFrame k r i).blocked (Event.tapes k a) (i+1) 11 z ∧
      (firstFrame k r i).openSite (Event.tapes k a) (i+1) (45-i) 11 z := by
  have l : i < 34 := by
    by_contra t
    apply g.2
    rw [min_eq_right (by omega : 45-i ≤ 11)]
    exact fullHorizon k a r g.1
  have u := g.2
  rw [min_eq_left (by omega : 11 ≤ 45-i),completeAt] at u
  push Not at u
  obtain ⟨z,d,e,f⟩ := u
  exact ⟨l,z,d,e,f,(firstCone k a r g.1 11 (by omega) z d e).resolve_left f⟩

theorem splitDeep (i : ℕ) : occurrenceCost (deepAt i) k n =
    occurrenceCost (fullAt i) k n + occurrenceCost (gapAt i) k n := by
  unfold occurrenceCost
  rw [←avgPlus]
  apply congrArg avg
  funext b
  rw [←mul_add,←avgPlus]
  apply congrArg (fun y => Load.unitCap k * avg y)
  funext x
  by_cases e : completeAt k b x i (min 11 (45-i)) <;> simp [Masks.ind,gapAt,fullAt,e]
#print axioms needTriple
#print axioms gapWitness
#print axioms splitDeep
end
end Short2755.Primary.RootGame.Alias29.Reentry

-- rss41003
