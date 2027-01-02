import Uniform2752LocalFourCost
import Uniform2754OrdinaryHistoryProbePickFundedBoard
import Uniform2754OrdinaryHistoryProbePickNetLedger
import Uniform2754OrdinaryHistoryProbePickBandsFinal
import Uniform2754OrdinaryHistoryOmit
import Uniform2752LocalFourSecond
import Uniform2754OrdinaryHistoryProbePickFundedLedger
import Uniform2752LocalFourTariffs
import Uniform2754ChainRimOffsetMatrix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
noncomputable section
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalRanks Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool (futurePath through36)
variable {H : Type} [Fintype H] [DecidableEq H]

open Wide.History2754.Witness.Discount Ordinary2754.Second Full2754.Positive

open Pool (BatchData)
open Paired.History2754Arrival

theorem averaged_min {k : Fin 3} {n : ℕ} {d : Fin 4} {C E : RowCost (Fin n)}
    (first : AveragedRowBound k n d C) (second : AveragedRowBound k n d E) :
    AveragedRowBound k n d (fun m g r b => min (C m g r b) (E m g r b)) := by
  intro c m S M g old r V A prior sv nv mv mid paid sectors b avail Z N sz nz mz nx bill last
  have hu := widthOK k
  have hw : ((routeOf k c).site 0).val < Event.width k := c.1.isLt
  have nn : 0 ≤ ∏ j,N j := prod_nonneg fun j _ =>
    (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw (nx j))
  beta_reduce
  rw [mul_min_of_nonneg _ _ nn]
  exact le_min (first c m S M g old r V A prior sv nv mv mid paid sectors b avail Z N sz nz mz nx
    bill last) (second c m S M g old r V A prior sv nv mv mid paid sectors b avail Z N sz nz mz nx
    bill last)

theorem averaged_netComputed (choose : Guide) (k : Fin 3) (n : ℕ) (l : 3 ≤ n) (h : n ≤ 28)
    (d : Fin 4) : AveragedRowBound k n d (limitedRow (netComputed choose k n d)) :=
  fromBoards k n d _ l h (netChecks k n d _ (netComputedLedger choose k n l h d).2)

theorem limitedRow_localFour (choose : Guide) (k : Fin 3) (n : ℕ) (d : Fin 4) :
    limitedRow (localFour choose k n d) =
      fun m g r b => min (limitedRow (netComputed choose k n d) m g r b)
        (netComputed1 choose k n d m g r b) := by
  funext m g r b
  simp only [limitedRow, localFour]
  exact min_right_comm _ _ _

theorem averaged_localFour (choose : Guide) (k : Fin 3) (n : ℕ) (l : 3 ≤ n) (h : n ≤ 28)
    (d : Fin 4) (second : AveragedRowBound k n d (netComputed1 choose k n d)) :
    AveragedRowBound k n d (limitedRow (localFour choose k n d)) := by
  rw [limitedRow_localFour]
  exact averaged_min (averaged_netComputed choose k n l h d) second

end Seam.PhysicalSum
end
noncomputable section
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

theorem last_mono (u k : ℕ) {C C' : RowCost H}
    (h : ∀ m g r z,limitedRow C m g r z ≤ limitedRow C' m g r z)
    (s : Bool) (l : Mask) (a : ℕ) (j : Band) (m : Mask) (g : H → Status) (r : H → Choice) :
    last u k C s l a j m g r ≤ last u k C' s l a j m g r := by
  unfold last plainKeep
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => Paired.costPos _ _ _ _ _)
  dsimp only
  split_ifs <;> first | exact h _ _ _ _ | exact le_rfl

theorem jointSum_mono (g : H → Status) (u b : ℕ) (f : Fin 4 → Bool) (m : Mask)
    (mark : (H → Choice) → H → Bool)
    {V V' : (H → Choice) → (H → Fin (radix b)) → ℚ} (hV : ∀ r z,V r z ≤ V' r z) :
    jointSum g u b f m mark V ≤ jointSum g u b f m mark V' := by
  unfold jointSum
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro z _
  dsimp only
  exact mul_le_mul_of_nonneg_left (hV _ _) (prod_nonneg fun j _ => Paired.costPos _ _ _ _ _)

theorem mask_mono (g : H → Status) (u k : ℕ) (f : Fin 4 → Bool) (l m : Mask) {C C' : RowCost H}
    (h : ∀ m g r z,limitedRow C m g r z ≤ limitedRow C' m g r z)
    (s : Bool) (a : ℕ) (j : Band) :
    mask g u k f l m C s a j ≤ mask g u k f l m C' s a j := by
  unfold mask
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply jointSum_mono
  intro r z
  unfold Paired.History2754Arrival.kept
  split_ifs
  · unfold afterCost
    exact mul_le_mul_of_nonneg_left (last_mono u k h s l a j m g r) (nonnegAvg _)
  · exact le_rfl

theorem exit_mono (u k : ℕ) (d : Fin 4) {C C' : RowCost H}
    (h : ∀ m g r z,limitedRow C m g r z ≤ limitedRow C' m g r z)
    (x : Bits 4) (i s : Bool) (g : H → Status) (a : ℕ) (j : Band) :
    exit u k d C x i s g a j ≤ exit u k d C' x i s g a j := by
  unfold exit
  exact max_le_max le_rfl (sum_le_sum fun m _ => mask_mono _ _ _ _ _ _ h _ _ _)

theorem step_mono (u b k : ℕ) (f : Fin 4 → Bool) {Q Q' : ℕ → Paired.Local H}
    (hQ : ∀ a i s g,Q a i s g ≤ Q' a i s g) (i s : Bool) (g : H → Status) (a : ℕ) :
    step u b k f Q i s g a ≤ step u b k f Q' i s g a := by
  unfold step
  apply sum_le_sum
  intro d _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply jointSum_mono
  intro r z
  unfold Paired.History2754Arrival.kept
  split_ifs
  · unfold quoteWord
    exact mul_le_mul_of_nonneg_left (hQ _ _ _ _) (nonnegAvg _)
  · exact le_rfl

theorem run_mono (u k : ℕ) (d : Fin 4) {C C' : RowCost H}
    (h : ∀ m g r z,limitedRow C m g r z ≤ limitedRow C' m g r z) (j : Band) :
    ∀ p a i s g,run u k d C j p a i s g ≤ run u k d C' j p a i s g := by
  intro p
  induction p with
  | zero =>
    intro a i s g
    simp only [run]
    exact Reentry.avgMono fun x => exit_mono u k d h x i s g a j
  | succ p ih =>
    intro a i s g
    simp only [run]
    exact Reentry.avgMono fun f => step_mono _ _ _ _ ih i s g a

theorem root_mono (u k : ℕ) (d : Fin 4) {C C' : RowCost H}
    (h : ∀ m g r z,limitedRow C m g r z ≤ limitedRow C' m g r z) (j : Band) :
    root u k d C j ≤ root u k d C' j := by
  unfold root Paired.normalized Paired.numerator
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro K _
  exact mul_le_mul_of_nonneg_left (run_mono u k d h j 7 0 _ _ _) (by positivity)

theorem bill_mono {C C' : Costs}
    (h : ∀ k n d m g r z,limitedRow (C k n d) m g r z ≤ limitedRow (C' k n d) m g r z)
    (cut : ℕ) (j : Band) :
    tableCost (bill C cut j) ≤ tableCost (bill C' cut j) := by
  apply tableMono
  intro k i
  unfold bill
  split_ifs
  · exact le_rfl
  · exact sum_le_sum fun d _ =>
      mul_le_mul_of_nonneg_left (root_mono _ _ _ (h k (i.val+1) d) j) (Load.capPos k)

theorem localFour_bill_le (choose : Guide) (cut : ℕ) (j : Band) :
    tableCost (bill (localFour choose) cut j) ≤ tableCost (bill (netComputed choose) cut j) := by
  apply bill_mono
  intro k n d m g r z
  unfold limitedRow
  exact min_le_min (localFour_le_left choose k n d m g r z) le_rfl

end Seam.PhysicalSum.Bands
end
noncomputable section
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalRanks Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool (futurePath through36)
variable {H : Type} [Fintype H] [DecidableEq H]

open Wide.History2754.Witness.Discount Ordinary2754.Second Full2754.Positive

open Pool (BatchData)
open Paired.History2754Arrival

theorem averaged_localFour_full (choose : Guide) (k : Fin 3) (n : ℕ) (l : 3 ≤ n) (h : n ≤ 28)
    (d : Fin 4) : AveragedRowBound k n d (limitedRow (localFour choose k n d)) :=
  averaged_localFour choose k n l h d (averaged_second choose k n d l h)

theorem fourLedgerRow (C : Costs)
    (p : ∀ k n, 3 ≤ n → n ≤ 28 → ∀ d,
      (∀ m g r b,0 ≤ C k n d m g r b) ∧ AveragedRowBound k n d (limitedRow (C k n d)))
    (cut : ℕ) {z : ℚ} (hz : 1 ≤ z) :
    tableCost actualFour ≤ tableCost (posted C cut) + tableCost (errorRate cut z) := by
  rw [←tablePlus]
  apply tableMono
  intro k i
  unfold actualFour posted errorRate
  by_cases low : i.val+1 ≤ 2
  · rw [if_pos low,if_pos low]
    have pos : 0 ≤ surcharge 7 cut z := mul_nonneg (by positivity) (errPos hz)
    exact le_add_of_nonneg_right (mul_nonneg (Load.capPos k) (mul_nonneg (by norm_num) pos))
  rw [if_neg low,if_neg low]
  have extra : Load.unitCap k * (4*surcharge 7 cut z) =
      ∑ _d : Fin 4,Load.unitCap k * surcharge 7 cut z := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  rw [extra,←sum_add_distrib]
  apply sum_le_sum
  intro d _
  rw [←mul_add]
  have lo : 3 ≤ i.val+1 := by omega
  have hi : i.val+1 ≤ 28 := by omega
  obtain ⟨nn,check⟩ := p k _ lo hi d
  refine (averagedCostReplay k _ d _ (limitedLow nn) check).trans ?_
  exact mul_le_mul_of_nonneg_left (omitRaw (widthOK k)
    (by rw [Fintype.card_fin];exact hi) cut hz d _) (Load.capPos k)

theorem localFour26 (choose : Guide) {x : ℚ}
    (receipt : tableCost (posted (localFour choose) 26) ≤ x/10^6) :
    tableCost actualFour ≤ (x+123/1000)/10^6 := by
  rw [add_div]
  refine (fourLedgerRow (localFour choose) ?_ 26 (by norm_num : (1:ℚ) ≤ 1664)).trans
    (add_le_add receipt error26)
  intro k n lo hi d
  exact ⟨fun m g r b => localFour_nonneg choose k n d m g r b,
    averaged_localFour_full choose k n lo hi d⟩

end Seam.PhysicalSum
end
noncomputable section
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}
namespace Cohorts
namespace Offset

def FourCheck (choose : Guide) (i : Fin 3) (n : ℕ) (d : Fin 4)
    (j : Band) (Y : WordPrice) :=
  let u := Event.width i
  ∀ (a : ℕ) (g : Fin n → Status),Well 7 g → ∀ m ∈ first d,∀ r ∈ Wide.available u 7 g,
    0 < transition g u 7 m r → activations g r < 26 →
    ∀ z ∈ Wide.available u 8 (moved 7 g r),activations (moved 7 g r) z < 26 →
      0 < (∏ x,Wide.fee u 8 (moved 7 g r x) (z x)) →
      tag false ∅ (max (max a (activations g r)) (activations (moved 7 g r) z)) = j →
      Tariffs u n d m g (Choice.plain ∘ r) z (choose i n d m g (Choice.plain ∘ r) z)
        (fun v => profile z (moved 7 g r) (lookup g r m Y v)) ∨
      Tariffs1 u n d m g (Choice.plain ∘ r) z (choose i n d m g (Choice.plain ∘ r) z)
        (fun v => profile z (moved 7 g r) (lookup g r m Y v))

theorem directPriceFour (choose : Guide) {j : Band} (direct : j.val < 3) (Y : Tables)
    (cert : ∀ i n, 3 ≤ n → n ≤ 28 → ∀ d, FourCheck choose i n d j (Y i n d)) :
    tableCost (bill (localFour choose) 26 j) ≤ tableCost (directEstimate j Y) := by
  refine matrixBound _ direct Y ?_
  intro i n lo hi d a g h m hm r hr e l z hz v w t
  unfold limitedRow
  rcases cert i n lo hi d a g h m hm r hr e l z hz v w t with s|s
  · exact (min_le_left ..).trans ((min_le_left ..).trans (tariffRow s))
  · exact (min_le_left ..).trans ((min_le_right ..).trans (tariffRow1 s))

end Offset
end Cohorts

theorem separatedFour (choose : Guide) (price : Band → ℚ)
    (receipt : ∀ j,tableCost (bill (localFour choose) 26 j) ≤ price j/10^6) :
    tableCost actualFour ≤ ((∑ j,price j)+123/1000)/10^6 := by
  apply localFour26 choose
  apply (collectBill _ _).trans
  rw [sum_div]
  exact sum_le_sum fun j _ => receipt j

theorem fourPricesLocal (choose : Guide) (Y : Band → Cohorts.Offset.Tables) (p : Band → ℚ)
    (cert : ∀ j : Band,j.val < 3 → ∀ i n,3 ≤ n → n ≤ 28 → ∀ d,
      Cohorts.Offset.FourCheck choose i n d j (Y j i n d))
    (direct : ∀ j : Band,j.val < 3 → tableCost (Cohorts.Offset.directEstimate j (Y j)) ≤ p j/10^6)
    (duty : ∀ j : Band,3 ≤ j.val → tableCost (bill (netComputed choose) 26 j) ≤ p j/10^6) :
    tableCost actualFour ≤ ((∑ j,p j)+123/1000)/10^6 := by
  refine separatedFour choose p ?_
  intro j
  by_cases h : j.val < 3
  · exact (Cohorts.Offset.directPriceFour choose h (Y j) (cert j h)).trans (direct j h)
  exact (localFour_bill_le choose 26 j).trans (duty j (by omega))

end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
