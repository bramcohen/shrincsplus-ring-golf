import Uniform2754HighSourceOrderedEventOrdForestGammaSites
import Uniform2754HighSourceOrderedEventOrdForestTailFlow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
noncomputable section
set_option maxHeartbeats 1200000

open ForestMass
variable (h : Bool)
local notation "b" => Rows.bits (rows h)

theorem tailOrphan_le (i : Fin 4) (x : Coord) :
    Forest.orph param b (i.val+42) x *
      (1+Forest.bb param (i.val+42)) * 6 ≤
    (units ((rows h).tailOrphan i.val x.val) : ℝ) := by
  let t := i.val+42
  have h8 : 8 ≤ t := by unfold t; omega
  have ht : t ≤ 45 := by unfold t; omega
  have ho := late_orphan_bounds h i.val (by omega) x
  have hv := ((rates (t:=t) (by omega)).2 h8).2
  have hb := add_nonneg (zero_le_one : (0:ℝ) ≤ 1) (premiums t).2
  rw [Rows.tailOrphan]
  rw [bb_r]
  have hk : (6:ℝ) = (↑(6*G : ℕ) : ℝ)/10^12 := by norm_num [G]
  rw [hk]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul ho.2 hv hb (ho.1.trans ho.2))
      (by positivity : (0:ℝ) ≤ (↑(6*G : ℕ) : ℝ)/10^12)).trans
        (numeric_orphan _ _ _ _ _ (den_pos h t x.val))


def tailBase (i : Fin 4) (x : Coord) (kid : Prop) [Decidable kid] : ℝ :=
  Forest.orph param b (i.val+42) x *
    (1+Forest.bb param (i.val+42)) * (6 : ℝ) +
    if kid then (6 : ℝ) else 0

theorem tailBase_bound (i : Fin 4) (x : Coord) (kid : Prop) [Decidable kid]
    (hk : kid → -2*x ∈ Date.pair (2*parentCC h (i.val+42)-2)) :
    let t := i.val+42
    let a := tailBase h i x kid
    let c := (units ((rows h).tailAct i.val (-2*x).val) : ℝ)
    0 ≤ a ∧ a ≤ c ∧ (-2*x ∈ window (winCC h t+1023) 4 → a*6 ≤ c) := by
  let t := i.val+42
  let y : Coord := -2*x
  let u := (rows h).tailOrphan i.val x.val
  let k := if y.val == (rows h).X t || y.val == ((rows h).X t+2)%2049 then
    6*G else 0
  let f := if (y.val+4098-((rows h).T t+1023))%2049 < 4 then 6 else 1
  have eq : (rows h).tailAct i.val y.val = (u+k)*f := by
    unfold Rows.tailAct
    dsimp only
    rw [inv_cc]
  have ek : (6 : ℝ) = units (6*G) := by
    norm_num [units,G]
  have base : tailBase h i x kid ≤ (units (u+k) : ℝ) := by
    have add : units (u+k) = units u + units k := by simp [units,add_div]
    rw [add,Rat.cast_add]
    refine add_le_add (tailOrphan_le h i x) ?_
    by_cases hkid : kid
    · rw [if_pos hkid,ek]
      unfold k
      rw [if_pos (kid_test h t y (hk hkid))]
    · rw [if_neg hkid]
      exact_mod_cast units_nonneg k
  have ha : 0 ≤ tailBase h i x kid := by
    have ho := (late_orphan_bounds h i.val (by omega) x).1
    have hb := add_nonneg (zero_le_one : (0:ℝ) ≤ 1) (premiums t).2
    apply add_nonneg (mul_nonneg (mul_nonneg ho hb) (by norm_num : (0:ℝ) ≤ 6))
    rw [ek]
    split
    · exact_mod_cast units_nonneg _
    · exact le_rfl
  have ef : (units ((rows h).tailAct i.val y.val) : ℝ) = (units (u+k) : ℝ) * f := by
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
    rw [if_pos (flag_test h t y hit)]
    push_cast
    exact mul_le_mul_of_nonneg_right base (by norm_num)

theorem gasGam_tail (i : Fin 4) (s : Coord) (x : Site → Coord)
    (kidsR : Finset Site) (At : Finset Coord)
    (hx : ∀ z, cc z - s = -2*x z)
    (hk : ∀ z ∈ kidsR, cc z - s ∈ Date.pair (2*parentCC h (i.val+42)-2))
    (hw : ∀ y ∈ At, y - s ∈ window (winCC h (i.val+42)+1023) 4) :
    gasGam gasU 6 6 (1+Forest.bb param (i.val+42))
      (fun z => Forest.orph param b (i.val+42) (x z)) kidsR At nxtRS ≤
      (tailGamma h i.val : ℝ) / G := by
  let t := i.val+42
  have site (z : Site) :
      0 ≤ tailBase h i (x z) (z ∈ kidsR) ∧
      tailBase h i (x z) (z ∈ kidsR) ≤ (lineQ ((rows h).tailAct i.val) s (cc z) : ℝ) ∧
      (cc z ∈ At → tailBase h i (x z) (z ∈ kidsR) * 6 ≤
        (lineQ ((rows h).tailAct i.val) s (cc z) : ℝ)) := by
    have r := tailBase_bound h i (x z) (z ∈ kidsR) (by rw [← hx]; exact hk z)
    unfold lineQ
    rw [hx]
    exact ⟨r.1,r.2.1,fun hm => r.2.2 (by rw [← hx]; exact hw _ hm)⟩
  have hg := gas_line ((rows h).tailAct i.val) s (fun z => tailBase h i (x z) (z ∈ kidsR)) At
    (fun z => (site z).1) (fun z => (site z).2.1) (fun z => (site z).2.2)
  have eq : siteAct 6 (1+Forest.bb param (i.val+42))
      (fun z => Forest.orph param b (i.val+42) (x z)) kidsR ∅ =
      fun z => tailBase h i (x z) (z ∈ kidsR) := by
    funext z
    simp only [siteAct,tailBase,show kids ∅ = ∅ by simp [kids],
      Finset.notMem_empty,if_false,add_zero]
  rw [gasGam,eq]
  rw [units,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast] at hg
  exact hg

#print axioms gasGam_tail
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
