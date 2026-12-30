import Uniform2752LargeFirstCompletion
import Uniform2752LargeFirstMatchCount

/-! RetainedContact2752 §2. Count the inverse images of the uniform
flip on each partially read word. The additional prefix flip in
`dirMatches` multiplies the answer by 16. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank
open Finset Retained
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

def fitsRead (s : Finset (Fin 4)) (v w : Retained.Bits) := ∀ i ∈ s, v i = w i

theorem flip_count (s : Finset (Fin 4)) (v w : Retained.Bits) :
    (univ.filter fun u => flip s u v = w).card =
      if fitsRead s v w then 2^s.card else 0 := by
  by_cases ok : fitsRead s v w
  · rw [if_pos ok]
    let b := fun i => xor (w i) (v i)
    have eq : (univ.filter fun u => flip s u v = w) =
        univ.filter fun u : Retained.Bits => ∀ i ∈ sᶜ, u i = b i := by
      ext u
      simp only [mem_filter,mem_univ,true_and,funext_iff]
      have bit (i : Fin 4) : xor (u i) (v i) = w i ↔ u i = b i := by
        unfold b
        cases u i <;> cases v i <;> cases w i <;> decide
      constructor
      · intro h i hi
        exact (bit i).mp (by simpa [Retained.flip,mem_compl.mp hi] using h i)
      · intro h i
        by_cases hi : i ∈ s
        · exact (if_pos hi).trans (ok i hi)
        · exact (if_neg hi).trans ((bit i).mpr (h i (mem_compl.mpr hi)))
    rw [eq,← Fintype.card_subtype]
    have le : s.card ≤ 4 := by simpa using card_le_univ s
    rw [completion_count,card_compl,Fintype.card_fin,Nat.sub_sub_self le]
  rw [if_neg ok]
  apply card_eq_zero.mpr
  refine eq_empty_iff_forall_notMem.mpr fun u hu => ok ?_
  intro i hi
  simpa only [Retained.flip,if_pos hi] using congrFun (mem_filter.mp hu).2 i

variable {n : ℕ}

def readCount (b : Retained.Bits) (a : Fin 5) (x : Draw n) (w : Retained.Bits) : ℕ :=
  let s := readSet a.val (readEnd b a x.2)
  if fitsRead s x.2 w then 2^s.card else 0

theorem complete_count (b : Retained.Bits) (a : Fin 5) (x : Draw n) (w : Retained.Bits) :
    (∑ u, if (completeDraw b a u x).2 = w then 1 else 0 : ℕ) = readCount b a x w := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  exact flip_count (readSet a.val (readEnd b a x.2)) x.2 w

theorem padded_count (b : Retained.Bits) (a : Fin 5) (x : Draw n) (w : Retained.Bits) :
    (∑ u, dirMatches a (completeDraw b a u x) w) = 16 * readCount b a x w := by
  have one (d : Draw n) : dirMatches a d w =
      ∑ v : Retained.Bits, if d.2 = (padDraw a v (d.1,w)).2 then (1 : ℕ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
    refine (prefix_count a d w).symm.trans ?_
    refine same_card _ _ _ _ fun v => ?_
    have eq (i : Fin 4) : (padDraw a v d).2 i = w i ↔ d.2 i = (padDraw a v (d.1,w)).2 i := by
      simp only [padDraw]
      split
      · cases v i <;> cases d.2 i <;> cases w i <;> decide
      · rfl
    exact funext_iff.trans ((forall_congr' eq).trans funext_iff.symm)
  simp_rw [one]
  rw [sum_comm]
  have hold (v : Retained.Bits) :
      readCount b a x (padDraw a v (x.1,w)).2 = readCount b a x w := by
    unfold readCount
    have h : fitsRead (readSet a.val (readEnd b a x.2)) x.2 (padDraw a v (x.1,w)).2 ↔
        fitsRead (readSet a.val (readEnd b a x.2)) x.2 w := by
      unfold fitsRead
      refine forall_congr' fun i => forall_congr' fun hi => ?_
      simp only [padDraw,if_neg (not_lt.mpr (mem_filter.mp hi).2.1)]
    simp only [h]
  change (∑ v : Retained.Bits, ∑ u,
    if (completeDraw b a u x).2 = (padDraw a v (x.1,w)).2 then (1 : ℕ) else 0) = _
  simp_rw [complete_count,hold]
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
  rfl

#print axioms flip_count
#print axioms complete_count
#print axioms padded_count
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank
