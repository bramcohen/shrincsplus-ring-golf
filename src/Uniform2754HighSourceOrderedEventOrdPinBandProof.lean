import Uniform2754HighSourceOrderedEventOrdPinBandCheck
import Uniform2754HighSourceOrderedEventOrdPinRawCap

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open Finset RunChain ForestMass PinFlow
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable (h : Bool) (path : ℕ → Site) (hp : ∀ t, path (t+1) = step (path t) ((rows h).bits t))
local notation "b" => Rows.bits (rows h)
local notation "R" => fullRoots path b
local notation "Q" => (param.q : ℚ)
local notation "r" => rowR param.u param.z
local notation "F" => Frow (ForestMass.weight param)
local notation "A" => rowA param
local notation "B" => rowB param
local notation "S" => table Q r F R A B 46
local notation "e" => bearing Q r F R B S

namespace Band

def value (m : ℕ) : ℝ := m / (unit : ℝ)

theorem unit_pos : 0 < (unit : ℝ) := by unfold unit; positivity

theorem mono {a c : ℕ} (hac : a ≤ c) : value a ≤ value c :=
  div_le_div_of_nonneg_right (by exact_mod_cast hac) unit_pos.le

private theorem scalar {n d m s k : ℕ} (hd : 0 < (d:ℝ))
    (hc : n * (m * D + s * unit) ≤ k*d*D) :
    (n:ℝ)/d * (value m + scaled s) ≤ value k := by
  have hu := unit_pos
  have hD := dpos
  have hh : (n:ℝ)*(m*(D:ℝ)+s*(unit:ℝ)) ≤ (k:ℝ)*d*D := by exact_mod_cast hc
  unfold value scaled
  field_simp
  linarith

variable (v : Data) (hv : ∀ t, 2 ≤ t → t ≤ 45 → allBelow (v.check (rows h) t) 2049 = true)
local notation "Z" => Forest.Off
include hv

theorem good {t : ℕ} (lo : 2 ≤ t) (hi : t ≤ 45) (x : Z) :
    v.check (rows h) t x.val = true :=
  allBelow_spec (hv t lo hi) x.val (ZMod.val_lt x)

theorem forward {t : ℕ} (ht : t ≤ 45) (x : Z) :
    0 ≤ total h t x ∧ total h t x ≤ value (v.M (rows h) t x.val) := by
  induction t generalizing x with
  | zero => simp [total,value]; positivity
  | succ s ih =>
    by_cases hz : s = 0
    · subst s
      simp [total,Forest.depth,value]
      positivity
    have hl : 2 ≤ s+1 := by omega
    have he := e_bounds_through h hl ht x
    have hc := good h v hv hl ht x
    simp only [Data.check,Bool.and_eq_true,decide_eq_true_eq] at hc
    have hv' : 0 ≤ arriving h (s+1) x ∧
        arriving h (s+1) x ≤ value (v.incoming (rows h) (s+1) x.val) := by
      unfold arriving Data.incoming
      rw [← par0_val,← par1_val,Nat.add_sub_cancel]
      specialize ih (by omega)
      refine ⟨add_nonneg (ih _).1 (ih _).1,?_⟩
      simpa only [value,Nat.cast_add,add_div] using add_le_add
        (ih (Forest.par0 b (s+1) x)).2 (ih (Forest.par1 b (s+1) x)).2
    rw [total_formula h hl,source_formula]
    refine ⟨mul_nonneg he.1 (add_nonneg hv'.1 (sc0 _)),?_⟩
    refine le_trans ?_ (scalar (den_pos h (s+1) x.val) hc.1.1)
    exact mul_le_mul he.2 (add_le_add_left hv'.2 _) (add_nonneg hv'.1 (sc0 _)) (he.1.trans he.2)

theorem edge_le {t : ℕ} (lo : 2 ≤ t) (hi : t ≤ 45) (x : Z) :
    Forest.eF param b t x ≤ value (v.E t x.val) := by
  have hc := good h v hv lo hi x
  simp only [Data.check,Bool.and_eq_true,decide_eq_true_eq] at hc
  apply (e_bounds_through h lo hi x).2.trans
  rw [value,div_le_div_iff₀ (den_pos h t x.val) unit_pos]
  exact_mod_cast hc.1.2

include hp in
theorem solo_le {t : ℕ} (lo : 2 ≤ t) (hi : t ≤ 45) (z : Site) :
    rawSolo R e (t,z) ≤ value (v.U t (off path t z).val) := by
  obtain _|s := t
  · omega
  let x := off path (s+1) z
  have hc := good h v hv lo hi x
  simp only [Data.check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  have hs := ForestMass.source_eq path b hp (s:=s) (by omega) (by omega) z
  rw [ForestMass.source,source_formula] at hs
  have hz : (rows h).src (s+1) x.val = 0 ↔ z ∉ kids (R s) := by
    have hh := dpos
    unfold scaled at hs
    change (if z ∈ kids (R s) then 1 else 0 : ℝ) =
      ((rows h).src (s+1) x.val : ℝ) / D at hs
    by_cases hk : z ∈ kids (R s)
    · rw [if_pos hk] at hs
      simp only [hk,not_true_eq_false,iff_false]
      intro he
      simp [he] at hs
    · rw [if_neg hk] at hs
      simpa [hk,div_eq_zero_iff,ne_of_gt hh] using hs.symm
  refine le_trans ?_ (mono hc.2)
  simp only [rawSolo,Nat.add_sub_cancel]
  by_cases hk : z ∈ kids (R s)
  · rw [if_pos hk,if_neg (mt hz.mp (not_not.mpr hk)),bearing_eq param path b hp hi]
    exact edge_le h v hv lo hi x
  · rw [if_neg hk,if_pos (hz.mpr hk)]
    change absolute h path (s+1) z ≤ _
    rw [absolute,background_eq param path b hp hi]
    refine le_trans ?_ (forward h v hv hi x).2
    rw [orph_formula h lo,total_formula h lo,source_formula, hz.mpr hk]
    simp [scaled,x]

#print axioms solo_le
end Band
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
