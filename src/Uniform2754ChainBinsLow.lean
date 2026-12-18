import Uniform2754ChainBinsLabels
import Uniform2754ChainBinsTrim
import Uniform2754SmallComplete
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Contacts Paired.ChainHistory ChainBins.Group
open Uniform2754.ChainActive Uniform2754.Small.Packed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
  {s : H → Kind} {A W L P : Finset H} {k m : ℕ}

theorem histSum (u b : ℕ) (s : H → Kind) (n : ℕ) (h : Fintype.card H = n)
    (D : ℕ) (f : ℕ → ℚ) :
    (∑ i ∈ range (n+1), (histAt u b s i:ℚ) / D * f i) =
    ∑ x : Labels u b s,
      ((∏ j, unitCost false false 0 (s j) (runs x j)) *
       (∑ z, Frame.outcome b (fun j => (runs x j).run) z) : ℕ) / (D:ℚ) *
       f (population (fun j => output (runs x j)) .center) := by
  simp only [histAt,Nat.cast_sum,sum_div,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  let z := population (fun j => output (runs x j)) .center
  have e : z ≤ n := (card_le_univ _).trans_eq h
  rw [sum_eq_single z]
  · rw [if_pos rfl]
  · intro i _ ne
    rw [if_neg (Ne.symm ne),Nat.cast_zero,zero_div,zero_mul]
  exact fun hn => False.elim (hn (mem_range.mpr (Nat.lt_succ_of_le e)))

def denom (b k m : ℕ) := Paths.radix b*(16*Paths.radix b)^k*(32768*Paths.radix b)^m

theorem priceEq (u b : ℕ) (f : ℕ → ℚ)
    (c : (univ.filter fun j : ↥P => s j.val = .center).card = k)
    (n : P.card = k+m)
    (active : ∀ j : ↥P, s j.val ≠ .one ∧ s j.val ≠ .two) :
    lowPrice u b s P f =
    ∑ i ∈ range (k+m+1), (hist u b k m i:ℚ) / denom b k m * f i := by
  have h : Fintype.card ↥P = k+m := (Fintype.card_coe P).trans n
  have z := histSum u b (fun j : ↥P => s j.val) (k+m) h (denom b k m) f
  simp_rw [canonicalHist u b _ c h active] at z
  rw [z,lowPrice]
  refine sum_congr rfl ?_
  intro x _
  unfold base rankPrice
  rw [productCost x false false 0 c n,←sum_div,h]
  simp only [denom,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sum,mul_pow,pow_add]
  change _ = ((∏ j : ↥P, unitCost false false 0 (s j.val) (Group.emit x j) : ℕ) : ℚ) *
    (∑ z, (Frame.outcome b (fun j => (Group.emit x j).run) z:ℚ)) / _ *
    f (population (fun j => output (Group.emit x j)) .center)
  ring

theorem low (a : A ⊆ Group.pool s .free) (w : W ⊆ Group.pool s .older)
    (l : L ⊆ Group.pool s .fresh) (u b : ℕ) (d : ℚ) (T : ℕ → ℚ) :
    let k := population s .center
    let m := A.card + W.card + L.card
    scalarBill u b s A W L d T true =
      ∑ i ∈ range (k+m+1), (hist u b k m i:ℚ) / denom b k m * survivalCost d T k m i := by
  let P := roster s A W L
  have c : Group.pool s .center ⊆ P :=
    fun _ hj => mem_union_left _ (mem_union_left _ (mem_union_left _ hj))
  have n : P.card = population s .center + (A.card + W.card + L.card) := by
    rw [show P = _ from rfl,rosterCard a w l];omega
  intro k m
  rw [lowEq a w l]
  apply priceEq _ _ _ (countCenter s c) n
  intro j
  have z := j.property
  simp only [P,roster,mem_union] at z
  rcases z with ((x|x)|x)|x
  · simp [(mem_filter.mp x).2]
  · simp [(mem_filter.mp (a x)).2]
  · simp [(mem_filter.mp (w x)).2]
  simp [(mem_filter.mp (l x)).2]

theorem denomEq (u b : ℕ) (h : k+m ≤ 8) :
    denominator u b k m = denom b k m := by
  have e : alphabet (shape u b) = Paths.radix b := by
    unfold alphabet shape Uniform2754.Small.Packed.skip Paths.radix
    split_ifs <;> omega
  rw [denominator,if_pos h]
  simp only [e,denom]

theorem fromHist {lowTable : Low} {v : Bank} (u : ℕ)
    (charge : ∀ b < 11, ∀ k m, k+m ≤ 8 → ∀ i ≤ k+m, hist u b k m i ≤ lowTable (shape u b) k m i) :
    LowMass H lowTable v u := by
  intro b hb s _ A W L a w l k m cut
  rw [low a w l,Uniform2754.Small.Packed.bill,denomEq u b cut]
  apply sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (charge b hb k m cut i
      (Nat.le_of_lt_succ (mem_range.mp hi)))) (by positivity))
    (by unfold survivalCost bound;positivity)

#print axioms fromHist
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
