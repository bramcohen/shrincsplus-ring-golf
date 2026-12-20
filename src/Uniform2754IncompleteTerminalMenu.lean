import Uniform2754IncompleteTerminalLaw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
open _root_.Uniform2754.IncompleteWord (live)
open _root_.Uniform2754.IncompleteEndFold (freshLaw)

def starters := (range 5).image Run.initial

def incomingAt (j : ℕ) :=
  insert (Run.visit j) (insert (Run.send j) (((range 5).filter (j < ·)).image (Run.joins j)))

def incomingSet (paid : Bool) :=
  (if paid then starters else ∅) ∪ (range 4).biUnion incomingAt

def lagAt (b : ℕ) (u : Run) :=
  match slotOf u with
  | none => 0
  | some j => b+j

theorem incomingSlot {j : ℕ} {u : Run} (h : u ∈ incomingAt j) : slotOf u = some j := by
  simp only [incomingAt,mem_insert,mem_image] at h
  rcases h with rfl|rfl|⟨_,_,rfl⟩ <;> rfl

theorem startersSum (p : ℕ → ℚ≥0) (M : ℕ) (s : Bool) :
    ∑ u ∈ starters, runLaw p u M s = live p 0 M s := by
  have inj : Function.Injective Run.initial := fun _ _ e => Run.initial.inj e
  rw [starters,sum_image inj.injOn,initialLaw]

theorem incomingSum (p : ℕ → ℚ≥0) (one : ∑ m ∈ range 16, p m = 1)
    (j M : ℕ) (s : Bool) :
    ∑ u ∈ incomingAt j, runLaw p u M s = _root_.Uniform2754.IncompleteWord.fresh p j M s := by
  have inj : Function.Injective (Run.joins j) := by intro _ _ e;simpa using e
  rw [incomingAt,sum_insert (by simp),sum_insert (by simp),sum_image inj.injOn,
    sum_filter,←add_assoc,freshRuns p one]

theorem menuLaw (p pr : ℕ → ℚ≥0) (one : ∑ m ∈ range 16, p m = 1)
    (b : ℕ) (paid : Bool) (M : ℕ) (s : Bool) :
    ∑ u ∈ incomingSet paid, pr (lagAt b u) * runLaw p u M s = freshLaw p pr b paid M s := by
  have disj : Disjoint (if paid then starters else ∅) ((range 4).biUnion incomingAt) := by
    refine disjoint_left.mpr fun u hu hv => ?_
    obtain ⟨j,_,m⟩ := mem_biUnion.mp hv
    split at hu
    · obtain ⟨d,_,rfl⟩ := mem_image.mp hu
      have a : (none : Option ℕ) = some j := incomingSlot m
      cases a
    simp at hu
  have apart : Set.PairwiseDisjoint (↑(range 4) : Set ℕ) incomingAt := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun u hi hj => ne (Option.some.inj
      ((incomingSlot hi).symm.trans (incomingSlot hj)))
  rw [incomingSet,sum_union disj,sum_biUnion apart,freshLaw]
  congr 1
  · split
    · rw [←startersSum,mul_sum]
      apply sum_congr rfl
      intro u hu
      obtain ⟨d,_,rfl⟩ := mem_image.mp hu
      rfl
    simp
  apply sum_congr rfl
  intro j _
  rw [←incomingSum p one,mul_sum]
  exact sum_congr rfl fun u hu => by rw [lagAt,incomingSlot hu]

#print axioms menuLaw
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
