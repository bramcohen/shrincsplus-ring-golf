import Uniform2754HighSourceOrderedEventOrdWordIndex

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
open Finset
noncomputable section
local notation "Z" => Forest.Off
variable (w : ℕ → Bool) (p : Forest.FPar)

def total (t : ℕ) (x : Z) : ℝ := ∑ k ∈ range t, Forest.depth p w t (k+1) x

def arriving (t : ℕ) (x : Z) :=
  total w p (t-1) (Forest.par0 w t x) + total w p (t-1) (Forest.par1 w t x)

theorem orph_formula {t : ℕ} (hl : 2 ≤ t) (x : Z) :
    Forest.orph p w t x = Forest.eF p w t x * arriving w p t x := by
  obtain _|_|s := t
  · omega
  · omega
  unfold arriving total Forest.orph
  rw [← sum_add_distrib,mul_sum]
  refine sum_bij' (fun i _ => i-2) (fun i _ => i+2) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_Icc,mem_range]; intros; omega
  · simp only [mem_Icc,mem_range]; intros; omega
  · simp only [mem_Icc]; intros; omega
  · intros; omega
  · intro i hi
    rw [mem_Icc] at hi
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi.1
    rw [Nat.add_comm 2 k,Nat.add_sub_cancel,Nat.add_sub_cancel,Forest.depth]

theorem total_formula {t : ℕ} (hl : 2 ≤ t) (x : Z) :
    total w p t x = Forest.eF p w t x * (arriving w p t x + Forest.d1 w t x) := by
  obtain _|_|s := t
  · omega
  · omega
  unfold total
  rw [sum_range_succ',Forest.depth,mul_add]
  unfold arriving total
  rw [← sum_add_distrib,mul_sum]
  simp only [Nat.add_sub_cancel,Forest.depth]

def augmented (t : ℕ) (x : Z) := total w p t x + if x = Forest.eps w t then 1 else 0

theorem total_step {s : ℕ} (hs : 1 ≤ s) (x : Z) :
    total w p (s+1) x = Forest.eF p w (s+1) x *
      (augmented w p s (Forest.par0 w (s+1) x) + augmented w p s (Forest.par1 w (s+1) x)) := by
  rw [total_formula w p (by omega)]
  simp only [arriving,Forest.d1,augmented,Nat.add_sub_cancel]
  ring

theorem root_empty {t : ℕ} (ht : 1 ≤ t) : total w p t (Forest.eps w t) = 0 := by
  by_cases h : t = 1
  · subst t
    simp [total,Forest.depth]
  rw [total_formula w p (by omega),Forest.eF_root,zero_mul]

theorem aug_reach {t : ℕ} (ht : 1 ≤ t) (x : Z) (h : augmented w p t x ≠ 0) :
    Reach w t x := by
  induction t generalizing x with
  | zero => omega
  | succ s ih =>
    by_cases hr : x = Forest.eps w (s+1)
    · rw [hr]
      exact reach_root w ht
    rw [augmented,if_neg hr,add_zero] at h
    by_cases hs : s = 0
    · subst s
      simp [total,Forest.depth] at h
    rw [total_step w p (by omega)] at h
    by_cases h0 : augmented w p s (Forest.par0 w (s+1) x) = 0
    · apply reach_parent1 w s
      apply ih (by omega)
      intro h1
      simp [h0,h1] at h
    · exact reach_parent0 w s x (ih (by omega) _ h0)

theorem total_reach {t : ℕ} (ht : 1 ≤ t) (x : Z) (h : total w p t x ≠ 0) :
    Reach w t x := by
  have hr : x ≠ Forest.eps w t := fun e => h (e.symm ▸ root_empty w p ht)
  apply aug_reach w p ht
  simpa [augmented,hr] using h

theorem unreachable {t : ℕ} (ht : 1 ≤ t) {x : Z} (h : ¬ Reach w t x) :
    augmented w p t x = 0 := by
  by_contra he
  exact h (aug_reach w p ht x he)

theorem path_empty {t : ℕ} (ht : 1 ≤ t) (hu : t ≤ 11) : total w p t 0 = 0 := by
  induction t with
  | zero => omega
  | succ s ih =>
    by_cases hs : s = 0
    · subst s
      simp [total,Forest.depth]
    have hs' : 1 ≤ s := by omega
    have e : augmented w p s 0 = 0 := by
      have h : (0:Z) ≠ Forest.eps w s := by
        unfold Forest.eps
        split <;> decide
      rw [augmented,ih hs' (by omega),if_neg h,add_zero]
    have ex := exclusive w hu 0
    rw [Nat.add_sub_cancel] at ex
    rw [total_step w p hs']
    cases he : w s with
    | false =>
      have h0 : Forest.par0 w (s+1) 0 = 0 := by simp [Forest.par0,he]
      rw [h0] at ex ⊢
      rw [e,unreachable w p hs' (fun h => ex ⟨reach_zero w s,h⟩),add_zero,mul_zero]
    | true =>
      have h1 : Forest.par1 w (s+1) 0 = 0 := by simp [Forest.par1,he]
      rw [h1] at ex ⊢
      rw [e,unreachable w p hs' (fun h => ex ⟨h,reach_zero w s⟩),add_zero,mul_zero]

#print axioms path_empty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
