import Uniform2754BlockMixed
namespace Uniform2754.Block
open Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

theorem collapse (f : ℕ → ℕ) : acc f 1445 = ∑ t : Rank, f t.val := by
  rw [acc_eq, ← Fin.sum_univ_eq_sum_range]

theorem alone : ∑ t : Rank, count (through 4 t) = 5615 := by
  rw [← aloneNum,collapse]
  exact sum_congr rfl fun t _ => (all_eq t).symm

theorem third : ∑ t : Rank, count (fun z => ∀ i, i ≠ 2 → hit t z i) = 176585 := by
  rw [← thirdNum,collapse]
  exact sum_congr rfl fun t _ => (exc_eq 2 t).symm

theorem last : ∑ t : Rank, count (through 3 t) = 174821 := by
  rw [← lastNum,collapse]
  exact sum_congr rfl fun t _ => (end_eq t).symm

theorem aidedFour : ∑ t : Rank, ∑ z : Rank, count (aided 4 t z) = 64343129 := by
  rw [← mixedNum,collapse]
  exact sum_congr rfl fun t _ => (extra_eq t).symm

theorem aidedThree : ∑ t : Rank, ∑ z : Rank, count (aided 3 t z) = 418147774 := by
  rw [← partialNum,collapse]
  exact sum_congr rfl fun t _ => (partial_eq t).symm

-- Little-endian direction differences. Slot numbers start at zero.
def depart (b : Fin 16) : ℕ :=
  if b.val%2 ≠ 0 then 0 else if b.val%4 ≠ 0 then 1 else
  if b.val%8 ≠ 0 then 2 else if b.val ≠ 0 then 3 else 4

def covers (b : Fin 16) (P : Fin 4 → Prop) :=
  ∀ i : Fin 4, i.val = depart b ∨ (i.val < depart b ∧ P i)

theorem direction (b : Fin 16) (P : Fin 4 → Prop) :
    covers b P ↔ if b = 0 then (∀ i : Fin 4, i.val < 4 → P i)
      else if b = 8 then (∀ i : Fin 4, i.val < 3 → P i) else False := by
  by_cases a : b = 0
  · subst b
    simp only [if_true, covers, show depart 0 = 4 by decide]
    exact ⟨fun h i hi => ((h i).resolve_left (by omega)).2,
           fun h i => Or.inr (⟨i.isLt,h i i.isLt⟩)⟩
  by_cases c : b = 8
  · subst b
    rw [if_neg a,if_pos rfl,covers,show depart 8 = 3 by decide]
    constructor
    · exact fun h i hi => ((h i).resolve_left (by omega)).2
    · intro h i
      by_cases e : i.val = 3
      · exact Or.inl e
      · exact Or.inr (⟨by omega,h i (by omega)⟩)
  rw [if_neg a,if_neg c,iff_false]
  have d : depart b < 3 := by unfold depart; split_ifs <;> omega
  intro h
  specialize h 3
  simp [show (3:ℕ) ≠ depart b by omega,show ¬(3:ℕ) < depart b by omega] at h

theorem splitDirs (F : Fin 16 → ℕ) (x y : ℕ)
    (hx : F 0 = x) (hy : F 8 = y) (hz : ∀ b, b ≠ 0 → b ≠ 8 → F b = 0) :
    ∑ b, F b = x + y := by
  have e : ∀ b, F b = (if b = 0 then x else 0) + (if b = 8 then y else 0) := by
    intro b
    by_cases a : b = 0
    · subst b; simp [hx]
    by_cases c : b = 8
    · subst b; simp [hy]
    simp [a,c,hz b a c]
  simp_rw [e]
  simp [sum_add_distrib]

theorem single :
    ∑ b : Fin 16, ∑ t : Rank, count (fun z => covers b (hit t z)) = 180436 := by
  apply splitDirs _ 5615 174821
  · simp only [direction,if_true]
    exact alone
  · simp only [direction,show (8 : Fin 16) ≠ 0 by decide, if_false, if_true]
    exact last
  · intro b a c; simp [count,direction,a,c]

theorem assisted :
    ∑ b : Fin 16, ∑ t : Rank, ∑ z : Rank,
      count (fun y => covers b (fun i => hit t z i ∨ (i=2 ∧ hit t y i))) = 482490903 := by
  apply splitDirs _ 64343129 418147774
  · simp only [direction,if_true]
    exact aidedFour
  · simp only [direction,show (8 : Fin 16) ≠ 0 by decide, if_false, if_true]
    exact aidedThree
  · intro b a c; simp [count,direction,a,c]
#print axioms single
#print axioms assisted
#print axioms third
end
end Uniform2754.Block
