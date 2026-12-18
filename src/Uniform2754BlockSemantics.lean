import Uniform2754BlockCounts
namespace Uniform2754.Block
open Short2755.Primary.RootGame.Alias29.Paths
open _root_.Alias29.CDF _root_.Alias29.Alphabet Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def hit (t z : Rank) (i : Fin 4) : Prop := vec 2 t i ≤ vec 2 z i
def through (s : ℕ) (t z : Rank) : Prop := ∀ i : Fin 4, i.val < s → hit t z i
def count (P : Rank → Prop) := (univ.filter P).card
def aided (s : ℕ) (t z y : Rank) : Prop :=
  ∀ i : Fin 4, i.val < s → hit t z i ∨ (i=2 ∧ hit t y i)

theorem rv (t : Rank) (i : Fin 4) : rev t.val i = 8 - vec 2 t i := by
  unfold rev vec digitAt
  rw [show (4*2+i.val)%4=i.val by omega]
  rfl

theorem rev_hit (t z : Rank) (i : Fin 4) :
    rev z.val i ≤ rev t.val i ↔ hit t z i := by
  have a : vec 2 t i ≤ 8 := bounded 2 t _
  have b : vec 2 z i ≤ 8 := bounded 2 z _
  rw [rv,rv,hit]
  omega

theorem all_eq (t : Rank) : full t.val = count (through 4 t) := by
  rw [full,offers_eq (rev t.val) (by intro i; simp [rev]),count]
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h i _ => (rev_hit t z i).mp (h i),fun h i => (rev_hit t z i).mpr (h i i.isLt)⟩

theorem exc_eq (s : Fin 4) (t : Rank) : exceptAt s t.val =
    count (fun z => ∀ i, i ≠ s → hit t z i) := by
  rw [exceptAt,offers_eq _ (by intro i; split <;> simp [rev]),count]
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h i ne
    exact (rev_hit t z i).mp (by simpa [ne] using h i)
  · intro h i
    dsimp only
    split
    · exact Nat.sub_le ..
    · exact (rev_hit t z i).mpr (h i ‹_›)

theorem end_eq (t : Rank) : exceptAt 3 t.val = count (through 3 t) := by
  rw [exc_eq]
  apply congrArg count
  funext z
  apply propext
  exact ⟨fun h i hi => h i (by omega), fun h i hi => h i (by omega)⟩

theorem two_eq (t : Rank) : firstTwo t.val = count (through 2 t) := by
  rw [firstTwo,offers_eq _ (by intro i; split <;> simp [rev]),count]
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h i hi
    exact (rev_hit t z i).mp (by simpa [hi] using h i)
  · intro h i
    dsimp only
    split
    · exact (rev_hit t z i).mpr (h i ‹_›)
    · exact Nat.sub_le ..

theorem only_eq (t : Rank) : only 2 t.val = count (fun y => hit t y 2) := by
  rw [only,offers_eq _ (by intro i; split <;> simp [rev]),count]
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h
    exact (rev_hit t z 2).mp (by simpa using h 2)
  · intro h i
    by_cases e : i=2
    · subst i; simpa using (rev_hit t z 2).mpr h
    · simp [e,rev]
end
end Uniform2754.Block
