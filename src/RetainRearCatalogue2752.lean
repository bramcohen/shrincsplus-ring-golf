import RetainRearOptions2752
import Uniform2754OrdinaryHistorySlot

namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.RearGeometry2752
open Contacts Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (size)
open Wide.History2754 (catalogue)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

def key (j : ℕ) := (half j).toNat - 2

theorem size_pos (j : ℕ) : 0 < size j := by unfold size; positivity

theorem interior_pos (j : ℕ) (h : 0 < j) : 1 < size j := by
  cases j with
  | zero => omega
  | succ j =>
    have a := size_pos j
    rw [show size (j+1) = size j*2 by simp [size, pow_succ]]
    omega

theorem shape (j n : ℕ) (hu : j ≤ 8) :
    (options 8 j n).Nonempty ↔
      n = key j ∨ ∃ i, 0 < i ∧ j = i+1 ∧ n = key i := by
  constructor
  · rintro ⟨x,hx⟩
    rw [options_eq _ _ hu] at hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    obtain ⟨lo,hi⟩ := mem_Icc.mp hx
    split at h
    · exact Or.inl h.symm
    · rename_i neg
      right
      cases j with
      | zero =>
        norm_num [last,size] at hi
        omega
      | succ i =>
        rw [last_succ] at hi neg
        have pos : 0 < i := by
          by_contra! a
          have z : i = 0 := by omega
          subst i
          norm_num [size] at hi neg
          omega
        refine ⟨i,pos,rfl,?_⟩
        rw [key, half_step (Nat.le_of_succ_le hu)]
        exact h.symm
  · rintro (rfl | ⟨i,h,rfl,rfl⟩)
    · rw [key, endpoints j hu]
      exact ⟨0,by simp⟩
    · rw [key, interior i hu]
      have a := interior_pos i h
      exact ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩

theorem catalogue_iff (d : Fin 4) (J : ℕ) (t : Wide.Ticket) :
    t ∈ catalogue d J ↔ t.d = d ∧ t.j ≤ J ∧
      (t.n = key t.j ∨ ∃ i, 0 < i ∧ t.j = i+1 ∧ t.n = key i) := by
  rw [← shape t.j t.n t.small]
  constructor
  · intro h
    unfold catalogue at h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    split at hj
    · rename_i le
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      exact ⟨rfl,le,x,mem_filter.mpr ⟨hx,by norm_num⟩⟩
    · simp at hj
  · rintro ⟨e,l,a⟩
    exact Wide.History2754.listed d J t e l a

theorem key_anti {i j : ℕ} (lt : i < j) (hu : j ≤ 8) : key j < key i := by
  induction j with
  | zero => omega
  | succ j ih =>
    have a := half_pos (j+1+1)
    have b := half_step hu
    have c := half_step (Nat.le_of_succ_le hu)
    have step : key (j+1) < key j := by unfold key; omega
    rcases (Nat.lt_succ_iff.mp lt).eq_or_lt with e | h
    · subst i; exact step
    · exact step.trans (ih h (Nat.le_of_succ_le hu))

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.RearGeometry2752
