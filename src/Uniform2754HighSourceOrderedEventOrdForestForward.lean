import Uniform2754HighSourceOrderedEventOrdForestBearing
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open ForestMass
noncomputable section
set_option maxHeartbeats 1600000

open Finset
variable (h : Bool)
local notation "b" => Rows.bits (rows h)
local notation "Z" => Forest.Off


def total (t : ℕ) (x : Z) : ℝ := ∑ k ∈ range t, Forest.depth param b t (k+1) x

def arriving (t : ℕ) (x : Z) :=
  total h (t-1) (Forest.par0 b t x) + total h (t-1) (Forest.par1 b t x)

theorem orph_formula {t : ℕ} (hl : 2 ≤ t) (x : Z) :
    Forest.orph param b t x = Forest.eF param b t x * arriving h t x := by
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
    total h t x = Forest.eF param b t x * (arriving h t x + Forest.d1 b t x) := by
  obtain _|_|s := t
  · omega
  · omega
  unfold total
  rw [sum_range_succ',Forest.depth,mul_add]
  unfold arriving total
  rw [← sum_add_distrib,mul_sum]
  simp only [Nat.add_sub_cancel,Forest.depth]

theorem source_formula (t : ℕ) (x : Z) : Forest.d1 b t x = scaled ((rows h).src t x.val) := by
  simp only [Forest.d1,Rows.src,root_iff,par0_val,par1_val,beq_iff_eq]
  have hd := dpos
  split_ifs <;> simp [scaled,add_div,ne_of_gt hd]

private theorem div_mult {u m w d : ℕ} (hd : 0 < (d:ℝ)) (hc : u*m ≤ w*d) :
    (u:ℝ)/d * scaled m ≤ scaled w := by
  have hp := dpos
  unfold scaled
  field_simp
  first | exact_mod_cast hc | rw [mul_comm _ (w:ℝ)]; exact_mod_cast hc

theorem incoming_bounds {t : ℕ} (ih : ∀ y, 0 ≤ total h (t-1) y ∧
    total h (t-1) y ≤ scaled ((rows h).M (t-1) y.val)) (x : Z) :
    0 ≤ arriving h t x ∧ arriving h t x ≤ scaled ((rows h).inc t x.val) := by
  unfold arriving Rows.inc
  rw [← par0_val,← par1_val]
  refine ⟨add_nonneg (ih _).1 (ih _).1,?_⟩
  simpa only [scaled,Nat.cast_add,add_div] using add_le_add (ih (Forest.par0 b t x)).2
    (ih (Forest.par1 b t x)).2

theorem total_bounds {t : ℕ} (ht : t ≤ 41) (x : Z) :
    0 ≤ total h t x ∧ total h t x ≤ scaled ((rows h).M t x.val) := by
  induction t generalizing x with
  | zero => simpa [total] using sc0 ((rows h).M 0 x.val)
  | succ s ih =>
    by_cases hz : s = 0
    · subst s
      simpa [total,Forest.depth] using sc0 ((rows h).M 1 x.val)
    have hl : 2 ≤ s+1 := by omega
    have he := e_bounds h hl ht x
    have hv := incoming_bounds h (t:=s+1) (ih (by omega)) x
    have hc := (check_at h hl (by omega) x).2.1 ht
    rw [Rows.forward,decide_eq_true_eq] at hc
    rw [total_formula h hl,source_formula]
    refine ⟨mul_nonneg he.1 (add_nonneg hv.1 (sc0 _)),?_⟩
    refine le_trans ?_ (div_mult (den_pos h (s+1) x.val) hc)
    refine mul_le_mul he.2 ?_ (add_nonneg hv.1 (sc0 _)) (he.1.trans he.2)
    simpa only [scaled,Nat.cast_add,add_div] using add_le_add_left hv.2 (scaled ((rows h).src (s+1) x.val))

theorem orphan_bounds {t : ℕ} (hl : 2 ≤ t) (ht : t ≤ 41) (x : Z) :
    0 ≤ Forest.orph param b t x ∧ Forest.orph param b t x ≤
    ((rows h).num t x.val : ℝ) / (rows h).den t x.val * scaled ((rows h).inc t x.val) := by
  rw [orph_formula h hl]
  have he := e_bounds h hl ht x
  have hv := incoming_bounds h (t:=t) (total_bounds h (by omega)) x
  exact ⟨mul_nonneg he.1 hv.1, mul_le_mul he.2 hv.2 hv.1 (he.1.trans he.2)⟩

#print axioms orphan_bounds
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
