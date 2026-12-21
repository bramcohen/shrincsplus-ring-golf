import Uniform2754HighSourceOrderedEventOrdWordCore

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

/-- Only the factors at dates 1 through 45 can be charged. -/
private theorem cap_without_zero (G : ℕ → ℕ)
    (hprod : 1600 * (∏ s ∈ Finset.range 46, if s = 0 then (2^32)^4 else G s) ≤
      1601 * ((2^32)^4)^46) :
    Cg (fun s => if s = 0 then 1 else (G s : ℚ) / ((2^32 : ℕ) : ℚ)^4) 46 0 ≤
      1601 / 1600 := by
  let H (s : ℕ) := if s = 0 then (2^32)^4 else G s
  have he (s : ℕ) : (if s = 0 then 1 else (G s : ℚ) / ((2^32 : ℕ) : ℚ)^4) =
      (H s : ℚ) / ((2^32 : ℕ) : ℚ)^4 := by
    by_cases h : s = 0 <;> norm_num [h,H]
  rw [funext he, Cg_eq_prod]
  change 1600 * (∏ s ∈ Finset.range 46, H s) ≤ 1601 * ((2^32)^4)^46 at hprod
  have hc : (1600:ℚ) * (∏ s ∈ Finset.range 46, (H s : ℚ)) ≤ 1601 * ((2^32)^4)^46 := by
    exact_mod_cast hprod
  simp only [zero_add, prod_div_distrib, prod_const, card_range, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [hc]

private theorem skip_Wq1 : Cg (fun s => if s = 0 then 1 else (GFWq1 s : ℚ) / ((2^32 : ℕ) : ℚ)^4) 46 0 ≤ 1601 / 1600 :=
  cap_without_zero GFWq1 (by decide +kernel)

private theorem skip_Fq1 : Cg (fun s => if s = 0 then 1 else (GFFq1 s : ℚ) / ((2^32 : ℕ) : ℚ)^4) 46 0 ≤ 1601 / 1600 :=
  cap_without_zero GFFq1 (by decide +kernel)

private theorem skip_Wq29 : Cg (fun s => if s = 0 then 1 else (GFWq29 s : ℚ) / ((2^32 : ℕ) : ℚ)^4) 46 0 ≤ 1601 / 1600 :=
  cap_without_zero GFWq29 (by decide +kernel)

private theorem skip_Fq29 : Cg (fun s => if s = 0 then 1 else (GFFq29 s : ℚ) / ((2^32 : ℕ) : ℚ)^4) 46 0 ≤ 1601 / 1600 :=
  cap_without_zero GFFq29 (by decide +kernel)

private theorem row_root_budget {N N' u q : ℕ} {z : Bool} {tab : ℕ → ℕ → Bool → ℕ} {GamN : ℕ → ℕ} (hN : 0 < N) (hN' : 0 < N') (hu : 0 < u)
    (hq : 0 < q)
    (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))
    (roots : ℕ → Finset Site) (hr0 : roots 0 = ∅)
    (hrr : ∀ a, roots (a + 1) ⊆ {rt path bit a}) (hcc : ∀ a, (roots a).card ≤ ccf a)
    (hpos : ∀ t, t < 46 → 0 < FlN N' (rowWl N' u q z) t ∧ 0 < klN N' (rowWl N' u q z) t)
    (hT : TabOK N tab (specAN N N' u q z) (specBN N N' u q z) (specPP N u q z) GamN)
    (n : ℕ) (hn : n ≤ 46)
    (hCg : Cg (fun s => if s = 0 then 1 else (GamN s : ℚ) / (N : ℚ) ^ 4) n 0 ≤ 1601 / 1600)
    (hwoL2 : woLate2 (q : ℚ) (rowR u z) (Frow (fun t => (q : ℚ) * rowR u z t)) roots
      (fun s => max ((Frow (fun t => (q : ℚ) * rowR u z t) s)⁻¹ - 1) 0)
      (fun s => max (((q : ℚ) * rowR u z s + Frow (fun t => (q : ℚ) * rowR u z t) (s + 1))⁻¹ - 1) 0) n ≤
      13 / 10 - 1601 / 1600) :
    GC (q : ℚ) (rowR u z) (Frow (fun t => (q : ℚ) * rowR u z t)) roots
      (fun s => max ((Frow (fun t => (q : ℚ) * rowR u z t) s)⁻¹ - 1) 0)
      (fun s => max (((q : ℚ) * rowR u z s + Frow (fun t => (q : ℚ) * rowR u z t) (s + 1))⁻¹ - 1) 0)
      n 0 ∅ ≤ 13 / 10 := by
  set w : ℕ → ℚ := fun t => (q : ℚ) * rowR u z t with hwdef
  have hw0 : ∀ t, 0 ≤ w t := fun t => mul_nonneg (Nat.cast_nonneg _) (rowR_nonneg u z t)
  have h46pos : 0 < w 46 := by
    have h1 : ¬ (isZero u z 46 = true) := by
      unfold isZero
      have : 1024 < u * 2 ^ 46 := by
        have : 2 ^ 46 ≥ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
        nlinarith
      have h2 : Nat.ble (u * 2 ^ 46) 1024 = false := by
        rw [Bool.eq_false_iff]
        intro h
        have := Nat.le_of_ble_eq_true h
        omega
      rw [h2, Bool.and_false]
      exact Bool.false_ne_true
    have hc : 0 < cnt u 46 := by
      unfold cnt
      have : 1 ≤ u * 2 ^ 46 := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by positivity))
      exact Nat.div_pos (by omega) (by norm_num)
    show 0 < (q : ℚ) * rowR u z 46
    unfold rowR
    rw [if_neg h1]
    positivity
  have hr : RatesOK (q : ℚ) (rowR u z) (Frow w) := ratesOK_row w q (rowR u z) (fun t => rfl) hw0 h46pos
  have hcard : ∀ t, (roots t).card ≤ 1 := by
    intro t
    refine le_trans (hcc t) ?_
    unfold ccf; split_ifs <;> omega
  exact row_gc_le2_budget true (1601/1600) hN hN' hu hq path bit hp roots hr0 hrr hcc hpos hT n hn
    (by simpa only [true_and, eq_self_iff_true] using hCg)
    (labelledBound2_holds hr roots (fun s => le_max_right _ _) (fun s => le_max_right _ _) hcard n) (by rw [← woLate2_eq_wo2 path bit hp roots hr0 hrr n]; exact hwoL2)

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
open Finset RunChain ForestMass
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable (large wide z : Bool) (w : ℕ → Bool) (path : ℕ → Site)
  (hp : ∀ t, path (t+1) = step (path t) (w t))
local notation "P" => parameters large wide z
local notation "R" => fullRoots path w
local notation "Q" => ((Forest.FPar.q P) : ℚ)
local notation "r" => rowR (Forest.FPar.u P) (Forest.FPar.z P)
local notation "F" => Frow (ForestMass.weight P)
local notation "A" => rowA P
local notation "B" => rowB P


include hp in
theorem core_skip_of_late (hl : woLate2 Q r F R A B 46 ≤ 13/10-1601/1600) :
    GC Q r F R A B 46 0 ∅ ≤ 13/10 := by
  have h0 : R 0 = ∅ := by simp [fullRoots]
  have hr : ∀ t, R (t+1) ⊆ {rt path w t} := by
    intro t
    unfold fullRoots
    split
    · simp
    · exact empty_subset _
  have hc : ∀ t, (R t).card ≤ ccf t := by
    intro t
    unfold fullRoots ccf
    split <;> simp
  cases large <;> cases wide <;> cases z
  · exact row_root_budget (N := 2 ^ 32) (N' := 2 ^ 3000) (u := 16) (q := 1) (z := false) (tab := tabWq1) (GamN := GFWq1)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) path w hp R h0 hr hc (rowpos_W16q1)
          (tabOK_mono (tabOK_Wq1) (rowle_W16q1).1 (rowle_W16q1).2.1 (rowle_W16q1).2.2) 46 le_rfl skip_Wq1 hl
  · exact row_root_budget (N := 2 ^ 32) (N' := 2 ^ 3000) (u := 16) (q := 1) (z := true) (tab := tabFq1) (GamN := GFFq1)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) path w hp R h0 hr hc (rowpos_F16q1)
          (tabOK_mono (tabOK_Fq1) (rowle_F16q1).1 (rowle_F16q1).2.1 (rowle_F16q1).2.2) 46 le_rfl skip_Fq1 hl
  · exact row_root_budget (N := 2 ^ 32) (N' := 2 ^ 3000) (u := 64) (q := 1) (z := false) (tab := tabWq1) (GamN := GFWq1)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) path w hp R h0 hr hc (rowpos_W64q1)
          (tabOK_mono (tabOK_Wq1) (rowle_W64q1).1 (rowle_W64q1).2.1 (rowle_W64q1).2.2) 46 le_rfl skip_Wq1 hl
  · exact row_root_budget (N := 2 ^ 32) (N' := 2 ^ 3000) (u := 64) (q := 1) (z := true) (tab := tabFq1) (GamN := GFFq1)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) path w hp R h0 hr hc (rowpos_F64q1)
          (tabOK_mono (tabOK_Fq1) (rowle_F64q1).1 (rowle_F64q1).2.1 (rowle_F64q1).2.2) 46 le_rfl skip_Fq1 hl
  · exact row_root_budget (N := 2 ^ 32) (N' := 2 ^ 3000) (u := 16) (q := 29) (z := false) (tab := tabWq29) (GamN := GFWq29)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) path w hp R h0 hr hc (rowpos_W16q29)
          (tabOK_mono (tabOK_Wq29) (rowle_W16q29).1 (rowle_W16q29).2.1 (rowle_W16q29).2.2) 46 le_rfl skip_Wq29 hl
  · exact row_root_budget (N := 2 ^ 32) (N' := 2 ^ 3000) (u := 16) (q := 29) (z := true) (tab := tabFq29) (GamN := GFFq29)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) path w hp R h0 hr hc (rowpos_F16q29)
          (tabOK_mono (tabOK_Fq29) (rowle_F16q29).1 (rowle_F16q29).2.1 (rowle_F16q29).2.2) 46 le_rfl skip_Fq29 hl
  · exact row_root_budget (N := 2 ^ 32) (N' := 2 ^ 3000) (u := 64) (q := 29) (z := false) (tab := tabWq29) (GamN := GFWq29)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) path w hp R h0 hr hc (rowpos_W64q29)
          (tabOK_mono (tabOK_Wq29) (rowle_W64q29).1 (rowle_W64q29).2.1 (rowle_W64q29).2.2) 46 le_rfl skip_Wq29 hl
  · exact row_root_budget (N := 2 ^ 32) (N' := 2 ^ 3000) (u := 64) (q := 29) (z := true) (tab := tabFq29) (GamN := GFFq29)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) path w hp R h0 hr hc (rowpos_F64q29)
          (tabOK_mono (tabOK_Fq29) (rowle_F64q29).1 (rowle_F64q29).2.1 (rowle_F64q29).2.2) 46 le_rfl skip_Fq29 hl

include hp in
theorem core_skip_of_oriented
    (hl : ∀ v : ℕ → Bool, v 9 = true →
      woLate2 Q r F (fullRoots (Reflect.path v) v) A B 46 ≤ 13/10-1601/1600)
    {roots : ℕ → Finset Site} (hs : ∀ t, roots t ⊆ R t)
    {n : ℕ} (hn : n ≤ 46) :
    GC Q r F roots A B n 0 ∅ ≤ 13/10 := by
  have ha : ∀ t, 0 ≤ A t := fun _ => le_max_right _ _
  have hb : ∀ t, 0 ≤ B t := fun _ => le_max_right _ _
  apply (core_horizon (rateOK large wide z) ha hb hs hn 0 ∅).trans
  apply Reflect.oriented path w hp
  intro v hv
  exact core_skip_of_late large wide z v _ (Reflect.path_step v) (hl v hv)

#print axioms core_skip_of_oriented
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
