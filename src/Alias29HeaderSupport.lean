import Alias29HeaderSingle
namespace Alias29.Header
open Finset
variable {q : ℕ} {s : Stream q}
attribute [local irreducible] alive hit
set_option maxHeartbeats 900000
def early (w : ℕ → ℕ) (t : Tracks s) (i : Fin q) (k : ℕ) :=
  (if i ∈ pay t (5+k) (inside (pool s k)) then 2*w (k+1) else 0) +
  (if i ∈ pay t (5+k) (fringe (pool s k)) then w (k+1) else 0)

theorem sum_fee (w : ℕ → ℕ) (t : Tracks s) (e : Emissions s) (i : Fin q) :
    fullFee w t e i = (∑ k ∈ range 5, early w t i k) + lateFee w t e i := by
  have h (k : ℕ) : early w t i k = fee w t k i +
      if k=0 then (if i ∈ pay t 5 (inside (alive s 5)) then 2*w 1 else 0) else 0 := by
    by_cases h : k = 0
    · subst k
      simp [fee,early,pool,expandAt,Nat.add_comm]
    · simp [fee,early,h]
  unfold fullFee allFee
  simp_rw [h,sum_add_distrib,sum_ite_eq' _ 0,if_pos (mem_range.mpr (show 0<5 by decide))]
  omega

theorem is_hit (t : Tracks s) (i : Fin q) (k : ℕ) :
    (i ∈ pay t (5+k) (inside (pool s k)) ∨
      i ∈ pay t (5+k) (fringe (pool s k))) → i ∈ hit t (5+k) := by
  rintro (h|h)
  · exact included t (fun _ m => mem_union.mpr (.inl (mem_inter.mp m).1)) h
  · refine included t ?_ h
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact mem_union.mpr (.inl (run_mem.mp h).1)
    · exact mem_union.mpr (.inr (mem_sdiff.mp h).1)

theorem separate (t : Tracks s) (i : Fin q) {k : ℕ} (hk : k < 5)
    (hi : i ∈ pay t (5+k) (inside (pool s k))) :
    i ∉ pay t (5+k) (fringe (pool s k)) := by
  intro hj
  obtain ⟨x,hx,ex⟩ := mem_image.mp (mem_filter.mp hi).2
  obtain ⟨y,hy,ey⟩ := mem_image.mp (mem_filter.mp hj).2
  obtain ⟨a,b⟩ := mem_inter.mp hx
  have he : key s (5+k) x = key s (5+k) y := ex.trans ey.symm
  have h1 := (pool_mem a).2
  have h2 : y ≤ 2^(5+k) := site_range (by
    rcases mem_union.mp hy with h|h
    · exact mem_union.mpr (.inl (run_mem.mp h).1)
    · exact mem_union.mpr (.inr (mem_sdiff.mp h).1))
  have h3 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5+k ≤ 9 by omega)
  rw [Nat.pow_add] at h2 h3
  unfold key at he
  have : x = y := by omega
  subst y
  rcases mem_union.mp hy with h|h
  · exact (mem_sdiff.mp h).2 b
  · exact (mem_sdiff.mp h).2 a

namespace Price
noncomputable section
theorem bump {x : ℝ} (hx : 1 ≤ x) {m a b : ℕ} (h : a ≤ b) :
    x^(m+a) ≤ x^a + x^b*(x^m-1) := by
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx h)
    (sub_nonneg.mpr (one_le_pow₀ (n:=m) hx))
  rw [pow_add]
  linarith

theorem fee_control (t : Tracks s) (e : Emissions s) (i : Fin q)
    {x : ℝ} (hx : 1 ≤ x) :
    let I := fun k => pay t (5+k) (inside (pool s k))
    let J := fun k => pay t (5+k) (_root_.Alias29.Header.fringe (pool s k))
    x^(fullFee (weight q) t e i) ≤ x^(lateFee (weight q) t e i) +
      ∑ k ∈ range 5, correction x q (alive s 5).card I J k i := by
  intro I J
  have zero (k : ℕ) (h : i ∉ hit t (5+k)) :
      early (weight q) t i k = 0 ∧ correction x q (alive s 5).card I J k i = 0 := by
    have ha : i ∉ I k := fun m => h (is_hit t i k (.inl m))
    have hb : i ∉ J k := fun m => h (is_hit t i k (.inr m))
    exact ⟨by unfold early; rw [if_neg ha,if_neg hb],by simp [correction,ha,hb]⟩
  rw [sum_fee]
  by_cases hm : ∃ k < 5, i ∈ hit t (5+k)
  · obtain ⟨k,hk,hi⟩ := hm
    have h0 (j : ℕ) (hj : j ∈ range 5) (hne : j ≠ k) : i ∉ hit t (5+j) := by
      intro h
      have := mem_range.mp hj
      rcases lt_or_gt_of_ne hne with h'|h'
      · exact exclusive t h hi (by omega) (by omega)
      · exact exclusive t hi h (by omega) (by omega)
    rw [sum_eq_single_of_mem k (mem_range.mpr hk) (fun j hj e => (zero j (h0 j hj e)).1),
      sum_eq_single_of_mem k (mem_range.mpr hk) (fun j hj e => (zero j (h0 j hj e)).2)]
    have hcap := late_bound_one (weight q) t e i
    rw [← scale] at hcap
    have hl : lateFee (weight q) t e i ≤ lim q (alive s 5).card := by
      unfold lim
      split at hcap <;> omega
    unfold early correction
    by_cases h : i ∈ I k
    · have hn : i ∉ J k := separate t i hk h
      rw [if_pos h,if_pos h,if_neg hn,if_neg hn,add_zero,add_zero]
      unfold ip
      apply bump hx
      split
      · rename_i hlt
        rw [if_neg (hits10 t (by omega) h),zero_add] at hcap
        exact hcap
      · exact hl
    · rw [if_neg h,if_neg h,zero_add,zero_add]
      by_cases hf : i ∈ J k
      · rw [if_pos hf,if_pos hf]
        exact bump hx hl
      · rw [if_neg hf,if_neg hf,zero_add,add_zero]
  · push Not at hm
    rw [sum_eq_zero (fun j hj => (zero j (hm _ (mem_range.mp hj))).1),
      sum_eq_zero (fun j hj => (zero j (hm _ (mem_range.mp hj))).2),zero_add,add_zero]
end
end Price
end Alias29.Header
