import Uniform2754HighSourceOrderedEventOrdForestSweep
import Uniform2754HighSourceOrderedEventOrdForestEnvelope

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
noncomputable section
set_option maxHeartbeats 1200000

open ForestMass
variable (h : Bool)
local notation "b" => Rows.bits (rows h)

def Rows.orphanN (a : Rows) (t j : ℕ) :=
  up (a.num t j * a.inc t j * a.partner t * a.kap t) (a.den t j * D^2)

theorem numeric_orphan (u m v k d : ℕ) (hd : 0 < (d:ℝ)) :
    (u:ℝ)/d * scaled m * scaled v * ((k:ℝ)/10^12) ≤
      (units (up (u*m*v*k) (d*D^2)) : ℝ) := by
  have hD := dpos
  have hh : (↑(u*m*v*k : ℕ) : ℝ) / ↑(d*D^2 : ℕ) ≤ ↑(up (u*m*v*k) (d*D^2)) := by
    have hu := (Rat.cast_le (K:=ℝ)).mpr (up_le (u*m*v*k) (d*D^2) (by exact_mod_cast
      (show 0 < (d:ℝ)*D^2 by positivity)))
    simpa only [Rat.cast_div,Rat.cast_natCast] using hu
  unfold scaled units G
  push_cast at *
  refine le_trans ?_ (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 1000000000000))
  exact le_of_eq (by field_simp; ring)

theorem orphanN_le (i : Fin 32) (x : Coord) :
    Forest.orph param b (i.val+10) x *
      (1+Forest.bb param (i.val+10)) * (kapF i : ℝ) ≤
    (units ((rows h).orphanN (i.val+10) x.val) : ℝ) := by
  let t := i.val+10
  have h8 : 8 ≤ t := by unfold t; omega
  have ht : t ≤ 41 := by unfold t; omega
  have ho := orphan_bounds h (by omega) ht x
  have hk : (kapF i : ℝ) = (kRate t : ℝ)/10^12 := by
    unfold kapF
    push_cast
    rfl
  have hv := ((rates (t:=t) (by omega)).2 h8).2
  have hb := add_nonneg (zero_le_one : (0:ℝ) ≤ 1) (premiums t).2
  rw [hk,Rows.orphanN,kk_r,bb_r]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul ho.2 hv hb (ho.1.trans ho.2))
      (by positivity : (0:ℝ) ≤ (kRate t : ℝ)/10^12)).trans
        (numeric_orphan _ _ _ _ _ (den_pos h t x.val))

theorem inv_cc (x : Coord) : (1024 * (-2*x).val)%2049 = x.val := by
  rw [← ZMod.val_natCast (n:=2049)]
  push_cast
  rw [ZMod.natCast_zmod_val,← mul_assoc,show (1024:Coord)*(-2) = 1 by decide,one_mul]

theorem kid_test (t : ℕ) (y : Coord)
    (hy : y ∈ Date.pair (2*parentCC h t-2)) :
    (y.val == (rows h).X t || y.val == ((rows h).X t + 2)%2049) = true := by
  rw [← X_eq] at hy
  simp only [Date.pair,Finset.mem_insert,Finset.mem_singleton] at hy
  simp only [Bool.or_eq_true,beq_iff_eq]
  rcases hy with rfl | rfl
  · left
    rw [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2049))
  · right
    rw [← ZMod.val_natCast (n:=2049)]
    push_cast
    rfl

theorem flag_test (t : ℕ) (y : Coord)
    (hy : y ∈ window (winCC h t+1023) 4) :
    (y.val + 4098 - ((rows h).T t + 1023))%2049 < 4 := by
  rw [← T_eq] at hy
  obtain ⟨i,hi,he⟩ := mem_window.mp hy
  have lt : (rows h).T t < 2049 := Nat.mod_lt _ (by decide)
  rw [← ZMod.val_natCast (n:=2049),Nat.cast_sub (by omega)]
  push_cast
  rw [ZMod.natCast_zmod_val,← he,show (4098:Coord) = 0 by decide,show
    ((↑((rows h).T t) : Coord) + 1023 + i + 0 - (↑((rows h).T t) + 1023)) =
      (i:Coord) by ring, ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  exact hi

def relAct (i : Fin 32) (x : Coord) (kid : Prop) [Decidable kid] : ℝ :=
  Forest.orph param b (i.val+10) x *
    (1+Forest.bb param (i.val+10)) * (kapF i : ℝ) +
    if kid then (kapF i : ℝ) else 0

theorem relAct_bound (i : Fin 32) (x : Coord) (kid : Prop) [Decidable kid]
    (hk : kid → -2*x ∈ Date.pair (2*parentCC h (i.val+10)-2)) :
    let t := i.val+10
    let a := relAct h i x kid
    let c := (units ((rows h).actN t (-2*x).val) : ℝ)
    0 ≤ a ∧ a ≤ c ∧ (-2*x ∈ window (winCC h t+1023) 4 → a*6 ≤ c) := by
  let t := i.val+10
  let y : Coord := -2*x
  let u := (rows h).orphanN t x.val
  let k := if y.val == (rows h).X t || y.val == ((rows h).X t+2)%2049 then
    (rows h).kap t else 0
  let f := if (y.val+4098-((rows h).T t+1023))%2049 < 4 then 6 else 1
  have eq : (rows h).actN t y.val = (u+k)*f := by
    unfold Rows.actN
    dsimp only
    rw [inv_cc]
    rfl
  have ek : (kapF i : ℝ) = units ((rows h).kap t) := by
    rw [kk_r]
    unfold units kapF G
    push_cast
    norm_num
    rfl
  have base : relAct h i x kid ≤ (units (u+k) : ℝ) := by
    have add : units (u+k) = units u + units k := by simp [units,add_div]
    rw [add,Rat.cast_add]
    refine add_le_add (orphanN_le h i x) ?_
    by_cases hkid : kid
    · rw [if_pos hkid,ek]
      unfold k
      rw [if_pos (kid_test h t y (hk hkid))]
    · rw [if_neg hkid]
      exact_mod_cast units_nonneg k
  have ha : 0 ≤ relAct h i x kid := by
    have ho := (orphan_bounds h (t:=t) (by unfold t; omega) (by unfold t; omega) x).1
    have hb := add_nonneg (zero_le_one : (0:ℝ) ≤ 1) (premiums t).2
    have hp : (0:ℝ) ≤ kapF i := by rw [ek]; exact_mod_cast units_nonneg _
    apply add_nonneg (mul_nonneg (mul_nonneg ho hb) hp)
    rw [ek]
    split
    · exact_mod_cast units_nonneg _
    · exact le_rfl
  have ef : (units ((rows h).actN t y.val) : ℝ) = (units (u+k) : ℝ) * f := by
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

theorem gasGam_all (i : Fin 32) (s : Coord) (x : Site → Coord)
    (kidsR : Finset Site) (At : Finset Coord)
    (hx : ∀ z, cc z - s = -2*x z)
    (hk : ∀ z ∈ kidsR, cc z - s ∈ Date.pair (2*parentCC h (i.val+10)-2))
    (hw : ∀ y ∈ At, y - s ∈ window (winCC h (i.val+10)+1023) 4) :
    gasGam gasU 6 (kapF i) (1+Forest.bb param (i.val+10))
      (fun z => Forest.orph param b (i.val+10) (x z)) kidsR At nxtRS ≤
      (gammaN h (i.val+10) : ℝ) / G := by
  let t := i.val+10
  have site (z : Site) :
      0 ≤ relAct h i (x z) (z ∈ kidsR) ∧
      relAct h i (x z) (z ∈ kidsR) ≤ (activityQ h t s (cc z) : ℝ) ∧
      (cc z ∈ At → relAct h i (x z) (z ∈ kidsR) * 6 ≤
        (activityQ h t s (cc z) : ℝ)) := by
    have r := relAct_bound h i (x z) (z ∈ kidsR) (by rw [← hx]; exact hk z)
    unfold activityQ
    rw [hx]
    exact ⟨r.1,r.2.1,fun hm => r.2.2 (by rw [← hx]; exact hw _ hm)⟩
  have hg := gas_le h t s (fun z => relAct h i (x z) (z ∈ kidsR)) At
    (fun z => (site z).1) (fun z => (site z).2.1) (fun z => (site z).2.2)
  have eq : siteAct (kapF i) (1+Forest.bb param (i.val+10))
      (fun z => Forest.orph param b (i.val+10) (x z)) kidsR ∅ =
      fun z => relAct h i (x z) (z ∈ kidsR) := by
    funext z
    simp only [siteAct,relAct,show kids ∅ = ∅ by simp [kids],
      Finset.notMem_empty,if_false,add_zero]
  rw [gasGam,eq]
  rw [units,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast] at hg
  exact hg

#print axioms gasGam_all

theorem gasGam_bound (i : Fin 31) (s : Coord) (x : Site → Coord)
    (kidsR : Finset Site) (At : Finset Coord)
    (hx : ∀ z, cc z - s = -2*x z)
    (hk : ∀ z ∈ kidsR, cc z - s ∈ Date.pair (2*parentCC h (i.val+11)-2))
    (hw : ∀ y ∈ At, y - s ∈ window (winCC h (i.val+11)+1023) 4) :
    gasGam gasU 6 (kapF i.succ) (1+Forest.bb param (i.val+11))
      (fun z => Forest.orph param b (i.val+11) (x z)) kidsR At nxtRS ≤
      (gammaN h (i.val+11) : ℝ) / G :=
  gasGam_all h i.succ s x kidsR At hx hk hw

#print axioms gasGam_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
