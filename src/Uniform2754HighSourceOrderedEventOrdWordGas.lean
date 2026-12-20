import Uniform2754HighSourceOrderedEventOrdWordFee
import Uniform2754HighSourceOrderedEventOrdForestGammaSites

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
open ForestMass
noncomputable section
set_option maxHeartbeats 1400000

variable (w : ℕ → Bool)
local notation "Z" => Forest.Off

variable {u : Data} {p : Forest.FPar} (hrate : Rates u p) (ok : Valid u)

def relAct (p : Forest.FPar) (t k : ℕ) (x : Coord) (kid : Prop) [Decidable kid] : ℝ :=
  Forest.orph p w t x *
    (1+Forest.bb p t) * (units k : ℝ) +
    if kid then (units k : ℝ) else 0

include hrate ok in
theorem relAct_bound {t : ℕ} (lo : 8 ≤ t) (hi : t ≤ 45) (k : ℕ) (x : Coord) (kid : Prop) [Decidable kid]
    (hk : kid → -2*x ∈ Date.pair (2*parentCC w t-2)) :
    let a := relAct w p t k x kid
    let c := (units (u.act t k (w (t-2)) (w (t-1)) (w t) (-2*x).val) : ℝ)
    0 ≤ a ∧ a ≤ c ∧ (-2*x ∈ window (winCC w t+1023) 4 → a*6 ≤ c) := by
  let y : Coord := -2*x
  let o := u.fee w t k x.val
  let addK := if y.val == X (w (t-2)) (w (t-1)) || y.val == (X (w (t-2)) (w (t-1))+2)%2049 then
    k else 0
  let f := if (y.val+4098-(T (w (t-1))+1023))%2049 < 4 then 6 else 1
  have eq : u.act t k (w (t-2)) (w (t-1)) (w t) y.val = (o+addK)*f := by
    unfold Data.act
    dsimp only
    rw [inv_cc]
    rfl
  have base : relAct w p t k x kid ≤ (units (o+addK) : ℝ) := by
    have add : units (o+addK) = units o + units addK := by simp [units,add_div]
    rw [add,Rat.cast_add]
    refine add_le_add (orphan_fee w hrate ok lo hi k x) ?_
    by_cases hkid : kid
    · rw [if_pos hkid]
      unfold addK
      rw [if_pos (kid_test w t y (hk hkid))]
    · rw [if_neg hkid]
      exact_mod_cast units_nonneg addK
  have ha : 0 ≤ relAct w p t k x kid := by
    have ho := (orphan_bounds w hrate ok lo hi x).1
    have hb := add_nonneg (zero_le_one : (0:ℝ) ≤ 1) (premiums p t).2
    have hp : (0:ℝ) ≤ units k := by exact_mod_cast units_nonneg _
    apply add_nonneg (mul_nonneg (mul_nonneg ho hb) hp)
    split
    · exact_mod_cast units_nonneg _
    · exact le_rfl
  have ef : (units (u.act t k (w (t-2)) (w (t-1)) (w t) y.val) : ℝ) = (units (o+addK) : ℝ) * f := by
    rw [eq]
    unfold units
    push_cast
    ring
  dsimp only
  rw [ef]
  refine ⟨ha,base.trans (le_mul_of_one_le_right (ha.trans base) ?_),?_⟩
  · unfold f
    split <;> norm_num
  · intro hit
    unfold f
    rw [if_pos (flag_test w t y hit)]
    push_cast
    exact mul_le_mul_of_nonneg_right base (by norm_num)

include hrate ok in
theorem gasGam_all {t : ℕ} (lo : 8 ≤ t) (hi : t ≤ 45) (k : ℕ) (s : Coord) (x : Site → Coord)
    (kidsR : Finset Site) (At : Finset Coord)
    (hx : ∀ z, cc z - s = -2*x z)
    (hk : ∀ z ∈ kidsR, cc z - s ∈ Date.pair (2*parentCC w t-2))
    (hw : ∀ y ∈ At, y - s ∈ window (winCC w t+1023) 4) :
    gasGam gasU 6 (units k) (1+Forest.bb p t)
      (fun z => Forest.orph p w t (x z)) kidsR At nxtRS ≤
      (u.gamma t k (w (t-2)) (w (t-1)) (w t) : ℝ) / G := by
  have site (z : Site) :
      0 ≤ relAct w p t k (x z) (z ∈ kidsR) ∧
      relAct w p t k (x z) (z ∈ kidsR) ≤ (lineQ (u.act t k (w (t-2)) (w (t-1)) (w t)) s (cc z) : ℝ) ∧
      (cc z ∈ At → relAct w p t k (x z) (z ∈ kidsR) * 6 ≤
        (lineQ (u.act t k (w (t-2)) (w (t-1)) (w t)) s (cc z) : ℝ)) := by
    have r := relAct_bound w hrate ok lo hi k (x z) (z ∈ kidsR) (by rw [← hx]; exact hk z)
    unfold lineQ
    rw [hx]
    exact ⟨r.1,r.2.1,fun hm => r.2.2 (by rw [← hx]; exact hw _ hm)⟩
  have hg := gas_line (u.act t k (w (t-2)) (w (t-1)) (w t)) s (fun z => relAct w p t k (x z) (z ∈ kidsR)) At
    (fun z => (site z).1) (fun z => (site z).2.1) (fun z => (site z).2.2)
  have eq : siteAct (units k) (1+Forest.bb p t)
      (fun z => Forest.orph p w t (x z)) kidsR ∅ =
      fun z => relAct w p t k (x z) (z ∈ kidsR) := by
    funext z
    simp only [siteAct,relAct,show kids ∅ = ∅ by simp [kids],
      Finset.notMem_empty,if_false,add_zero]
  rw [gasGam,eq]
  rw [units,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast] at hg
  exact hg

#print axioms gasGam_all
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
