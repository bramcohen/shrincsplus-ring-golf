import Uniform2754ChainRadiusProofJointTwist22
import Uniform2754ChainRadiusProofJointNeck22Proof
import Uniform2754ChainRadiusProofJointUniversal22
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open Bands.Cohorts.ChainRim
open _root_.RadiusMini.R22Grid
set_option exponentiation.threshold 32768


open MenuDP
open Bands.Cohorts.ChainRim.Adjusted.Tight

def Covers22 (m : Mask) : Prop :=
  ∀ (big : Bool) (x h : ℕ), x ≤ 8 → h ≤ x →
    initialRows 22 0 14 m big x 0 h ≤ initialRows 22 0 14 {0} big x 0 h

theorem groupMono22 (hh : Covers22 m) (lim : ℕ) (v : Mask) (D j a : ℕ) (hd : D ≤ 8) :
    integerGroup 22 0 8 lim m v D j a ≤ integerGroup 22 0 8 lim {0} v D j a := by
  simp only [integerGroup,sparseCell,loopEq]
  refine sum_le_sum fun B _ => sum_le_sum fun r _ => sum_le_sum fun x _ =>
    sum_le_sum fun h hx => ?_
  rw [mem_range] at hx
  split
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (hh B.high x h (by omega) (by omega))))
  exact le_rfl

theorem directMono22 (hh : Covers22 m) (unit p D : ℕ) (hd : D ≤ 8) :
    directTable unit 22 0 m 8 8 0 p 0 true D 0 ≤
      directTable unit 22 0 {0} 8 8 0 p 0 true D 0 := by
  unfold directTable
  refine sum_le_sum fun v _ => sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_
  unfold directRow
  refine sum_le_sum fun a _ => sum_le_sum fun k _ => ?_
  unfold dotDigit
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (groupMono22 hh _ _ _ _ _ hd)))

theorem coldMask22 {freq : Code → ℕ} {w : Window} {E L : ℕ} (ok : Possible 22 0 w E L freq)
    (eb : mass freq (fun _ => 1) = 8) (ea : mass freq (fun c => c.2.2.2) = 0)
    (hh : Covers22 m) (hl : m ∈ Bands.first 0) (M : Table 22 0 m 8 0 8 0)
    (R : ℕ → Fin 16 → ℕ → ℕ)
    (rank : ∀ p ≤ 6, ∀ i j, j ≤ 8+p →
      finalCost HistU16B8N1.catalogue 8 (2^500) (8+p) p 0 j i ≤ R p i j)
    (pay : ∀ p ≤ 6, ∀ D, 2 ≤ D → D ≤ 8-p → gridFee R p D * 2^320 ≤
      _root_.RadiusMini.R22Grid.weight (29*D+p) * common (2^500) 22) :
    histTotal 22 16 0 m freq 8 0 ≤ (readPrice 8 _root_.RadiusMini.R22Grid.weight freq _root_.RadiusMini.R22Grid.radix : ℚ) / ((2^320 : ℕ):ℚ) := by
  have small := eb.le.trans (show 8 ≤ 28 by decide)
  rw [shareTable ok (by decide) 16 m 8 0 8 0 eb ea (by decide) M]
  have safe : (∑ i ∈ range (29*8+1), _root_.RadiusMini.R22Grid.weight i)*2^128 ≤ _root_.RadiusMini.R22Grid.radix := by
    rw [listSums]
    exact _root_.RadiusMini.R22Grid.price.1
  have h : freq (2,1,2,1) = 0 ∧ freq (4,1,4,1) = 0 ∧ freq (8,0,8,1) = 0 := by
    simp [mass,ten] at ea
    omega
  have h1 : hotGroups freq = hotGroups freq22 := by
    simp only [hotGroups,hotCodes,List.map_cons,List.map_nil,groupOf,h.1,h.2.1,h.2.2]
    rfl
  have h2 : quietGroups freq = quietGroups freq22 := by
    simp only [quietGroups,h.1,h.2.1,h.2.2]
    rfl
  refine transfer 8 0 freq small _ _ _ (by positivity) (by unfold _root_.RadiusMini.R22Grid.radix; positivity)
    _root_.RadiusMini.R22Grid.weight safe ?_
  intro i _
  refine (mul_le_mul_of_nonneg_right
    (numericUpper (unit:=2^500) (by positivity) (by decide) (by decide) hl 16 8 8 0
      (by decide) (by decide) _ small M i) (Nat.cast_nonneg _)).trans ?_
  rw [h1,h2,entry22]
  split
  · rename_i bounded
    have hpos : 0 < (common (2^500) 22 : ℚ) := by
      unfold common Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.denominator MenuDP.precision
      positivity
    have hh : directTable (2^500) 22 0 m 8 8 0 (i%29) 0 true (i/29) 0 * 2^320 ≤
        _root_.RadiusMini.R22Grid.weight (29*(i/29)+i%29) * common (2^500) 22 := by
      refine (Nat.mul_le_mul_right _ (directMono22 hh _ _ _ (by clear * - bounded;omega))).trans ?_
      by_cases lo : i/29 ≤ 1
      · rw [free22 _ _ _ lo,zero_mul]
        exact Nat.zero_le _
      have hp : i%29 ≤ 6 := by clear * - bounded lo; omega
      have hD : 2 ≤ i/29 := Nat.lt_of_not_ge lo
      exact (Nat.mul_le_mul_right _ (gridLe R rank (i%29) hp (i/29))).trans
        (pay (i%29) hp (i/29) hD bounded.2)
    rw [show 29*(i/29)+i%29=i by clear * - i; omega] at hh
    rw [numericTable,div_mul_eq_mul_div,div_le_iff₀ hpos]
    exact_mod_cast hh
  rw [zero_mul]
  exact Nat.cast_nonneg _


#print axioms coldMask22
end Joint
end LatePair
end Duty
end

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open MenuDP MenuDP.BatchMenu MenuDP.BatchMenu.Join MenuDP.BatchMenu.Scalar.Direct
open WarmMini.Neck22
set_option maxHeartbeats 6000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 150000

theorem braidOk22 (L B : ℕ) (big : Bool) (l : List (Fin 4)) (h : ∀ i ∈ l,i ≠ 0)
    (n : ℕ) (hn : n ≤ 8) :
    Join.roll (fun i => (Neck22.earlyCard L big i,Neck22.earlyCard L big i)) l n B =
      braid B l n := by
  induction l generalizing n with
  | nil => rfl
  | cons i l ih =>
    rw [Join.roll,braid]
    apply Twist22.twistEq
    · exact fun j hj => ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) j (hj.trans hn)
    exact fun j hj => Neck22.exactCard L B big i (h i (by simp)) j (hj.trans hn)

theorem costOk22 (L B c : ℕ) (m : Mask) (big : Bool) (k : Fin 8)
    (e : earlySlots m 0 [0,1,2,3] = positions k) (n : ℕ) (hn : n ≤ 8) :
    BatchMenu.front L 22 0 c m big n B = WarmMini.Neck22.cost B (positions k) n := by
  rw [Join.frontEq,frontLayer,e,Join.rolled _ _ _ _ _ (Join.initial L 22 big)]
  apply Twist22.twistEq
  · have h : ∀ k : Fin 8, ∀ i : Fin 4,i ∈ positions k → i ≠ 0 := by decide +kernel
    exact fun j hj => braidOk22 L B big _ (h k) j (hj.trans hn)
  exact fun j hj => Twist22.frontBasic L B j c big (hj.trans hn)

theorem place22 : ∀ m : Mask, ∃ k : Fin 8, earlySlots m 0 [0,1,2,3] = positions k := by
  decide +kernel

theorem costLe22 (m : Mask) (big : Bool) (k : Fin 8)
    (e : earlySlots m 0 [0,1,2,3] = positions k) (n j : ℕ) (hn : n ≤ 8) (hj : j ≤ n) :
    initialRows 22 0 14 m big n 0 j * 1000000 ≤
      initialRows 22 0 14 {0} big n 0 j * WarmMini.Neck22.scale k := by
  obtain ⟨a,b⟩ := Twist22.checked ⟨n,by omega⟩ k
  have fit : BatchMenu.front n 22 0 14 m big n 1 < BatchMenu.radix n := by
    rw [costOk22 _ _ _ _ _ _ e _ hn]
    exact a
  rw [frontRead _ _ _ _ _ _ _ hj fit,pull,costOk22 _ _ _ _ _ _ e _ hn,zero_mul,zero_add]
  have v := b ⟨j,by omega⟩ hj
  cases big
  · rw [Pilot22Small.allRows _ _ _ hn hj]; exact v
  rw [Pilot22Big.allRows _ _ _ hn hj]; exact v

theorem covered22 (m : Mask) : Covers22 m := by
  obtain ⟨k,e⟩ := place22 m
  have hs : ∀ k : Fin 8,WarmMini.Neck22.scale k ≤ 1000000 := by decide +kernel
  intro big x h hx hh
  exact Nat.le_of_mul_le_mul_right
    ((costLe22 m big k e x h hx hh).trans (Nat.mul_le_mul_left _ (hs k))) (by decide)

open Bands.Cohorts.ChainRim
theorem profileAllMasks22 {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (ok : Possible 22 0 w E L freq)
    (eb : mass freq (fun _ => 1) = 8) (ea : mass freq (fun c => c.2.2.2) = 0)
    (m : Mask) (hl : m ∈ Bands.first 0) :
    histTotal 22 16 0 m freq 8 0 ≤
      (readPrice 8 _root_.RadiusMini.R22Grid.weight freq _root_.RadiusMini.R22Grid.radix : ℚ) / ((2^320 : ℕ):ℚ) :=
  coldMask22 ok eb ea (covered22 m) hl (tableDefault 22 0 m 8 0 8 0)
    compressedRank22 Narrow.Carry.pilotRank (fromPayments payments22)

#print axioms profileAllMasks22
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
