import Uniform2754HighSourceOrderedEventOrdForestTailRaise

/-! When the run price doubles and every site price halves, a
nonempty admissible slice still saves at least one factor of two. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

private theorem run_count (l : List ℕ) (h : AllGe 2 l) : 2*l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons n l ih =>
    have hn := h n (by simp)
    have hl := ih (fun m hm => h m (by simp [hm]))
    simp only [List.length_cons,List.sum_cons]
    omega

theorem gas_half {a b : Site → ℝ} {u : ℝ} (At : Finset Coord)
    (hu : 0 ≤ u) (hu' : u ≤ 2*(gasU : ℝ))
    (ha : ∀ z, 0 ≤ a z) (hab : ∀ z, 2*a z ≤ b z) :
    2 * gasZ u 6 a At nxtRS ≤ 1 + gasZ gasU 6 b At nxtRS := by
  unfold gasZ
  have he : (∅ : Finset Site) ∈ univ := mem_univ _
  rw [← sum_erase_add _ _ he,← sum_erase_add (univ : Finset (Finset Site)) _ he,nxtRS_empty]
  simp only [gasWt_empty]
  have aux : 2 * (∑ S ∈ (univ : Finset (Finset Site)).erase ∅,
      match nxtRS S with
      | none => (0:ℝ)
      | some l => gasWt u 6 a At S l) ≤
      ∑ S ∈ (univ : Finset (Finset Site)).erase ∅,
      match nxtRS S with
      | none => (0:ℝ)
      | some l => gasWt gasU 6 b At S l := by
    rw [mul_sum]
    apply sum_le_sum
    intro S hS
    cases ht : nxtRS S with
    | none => simp
    | some l =>
      have hl := (nxtRS_eq_some.mp ht).1
      have hf : ¬ IsFull S := by intro hh; rw [runsOf_of_full hh] at hl; cases hl
      have hr : l.length+1 ≤ S.card := by
        have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1)
        have hs := runsOf_sum hf hl
        have hh := run_count l (nxtRS_eq_some.mp ht).2
        omega
      have h0 : 0 ≤ (gasU:ℝ) := by norm_num [gasU]
      have hv := prod_le_prod (s:=S) (f:=fun z => 2*a z) (g:=b)
        (fun z _ => mul_nonneg (by norm_num) (ha z)) (fun z _ => hab z)
      rw [prod_mul_distrib,prod_const] at hv
      have hx : 2^(l.length+1) * ∏ z ∈ S, a z ≤ ∏ z ∈ S, b z :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr)
          (prod_nonneg fun z _ => ha z)).trans hv
      simp only [gasWt]
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by unfold xiW; positivity)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (pow_nonneg h0 _))
      have hh := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hu' l.length)
          (prod_nonneg (s:=S) fun z _ => ha z)) (by norm_num : (0:ℝ) ≤ 2)
      rw [mul_pow] at hh
      exact hh.trans_eq (by ring)
  rw [mul_add,mul_one,add_comm (1:ℝ),add_assoc,one_add_one_eq_two]
  exact add_le_add_left aux _

#print axioms gas_half
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
