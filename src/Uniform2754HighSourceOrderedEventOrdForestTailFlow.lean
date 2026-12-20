import Uniform2754HighSourceOrderedEventOrdForestTailNat
import Uniform2754HighSourceOrderedEventOrdForestEnvelope

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
noncomputable section
set_option maxHeartbeats 1200000

variable (h : Bool)
local notation "b" => Rows.bits (rows h)
local notation "Z" => Forest.Off

private theorem rounded {m u d : ℕ} (hd : 0 < (d:ℝ)) :
    (u:ℝ)/d * scaled m ≤ scaled (up (u*m) d) := by
  have hp := dpos
  unfold scaled
  field_simp
  have h := (Nat.lt_mul_div_succ (u*m) (show 0 < d by exact_mod_cast hd)).le
  change u*m ≤ d*up (u*m) d at h
  exact_mod_cast h

theorem inflow_bounds {n : ℕ} (ih : ∀ y, 0 ≤ total h (n+41) y ∧
    total h (n+41) y ≤ scaled ((rows h).flow n y.val)) (x : Z) :
    0 ≤ arriving h (n+42) x ∧ arriving h (n+42) x ≤ scaled ((rows h).inflow n x.val) := by
  unfold arriving Rows.inflow
  rw [← par0_val,← par1_val,show n+42-1 = n+41 by omega]
  refine ⟨add_nonneg (ih _).1 (ih _).1,?_⟩
  simpa only [scaled,Nat.cast_add,add_div] using add_le_add (ih (Forest.par0 b (n+42) x)).2
    (ih (Forest.par1 b (n+42) x)).2

theorem flow_bounds (n : ℕ) (hn : n ≤ 4) (x : Z) :
    0 ≤ total h (n+41) x ∧ total h (n+41) x ≤ scaled ((rows h).flow n x.val) := by
  induction n generalizing x with
  | zero => exact total_bounds h le_rfl x
  | succ n ih =>
    have he := e_bounds_through h (t:=n+42) (by omega) (by omega) x
    have hv := inflow_bounds h (n:=n) (ih (by omega)) x
    rw [total_formula h (by omega),source_formula,Rows.flow]
    refine ⟨mul_nonneg he.1 (add_nonneg hv.1 (sc0 _)),?_⟩
    refine le_trans ?_ (rounded (m:=(rows h).inflow n x.val + (rows h).src (n+42) x.val)
      (u:=(rows h).num (n+42) x.val) (den_pos h (n+42) x.val))
    refine mul_le_mul he.2 ?_ (add_nonneg hv.1 (sc0 _)) (he.1.trans he.2)
    simpa only [scaled,Nat.cast_add,add_div] using
      add_le_add_left hv.2 (scaled ((rows h).src (n+42) x.val))

theorem late_orphan_bounds (n : ℕ) (hn : n ≤ 3) (x : Z) :
    0 ≤ Forest.orph param b (n+42) x ∧ Forest.orph param b (n+42) x ≤
    ((rows h).num (n+42) x.val : ℝ) / (rows h).den (n+42) x.val *
      scaled ((rows h).inflow n x.val) := by
  rw [orph_formula h (by omega)]
  have he := e_bounds_through h (t:=n+42) (by omega) (by omega) x
  have hv := inflow_bounds h (flow_bounds h n (by omega)) x
  exact ⟨mul_nonneg he.1 hv.1, mul_le_mul he.2 hv.2 hv.1 (he.1.trans he.2)⟩

#print axioms late_orphan_bounds
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
