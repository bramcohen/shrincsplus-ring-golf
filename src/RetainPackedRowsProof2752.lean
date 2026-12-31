import RetainPackedRankBridge2752
import RetainPackedRows2752
import RetainWalkGroups2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Paired.Duty.Numeric Paired.RapidRank
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

def inputs (q n : ℕ) (V : ℕ → ℕ) (r : ℕ) :=
  if r%(q+1) ≤ n then V (r%(q+1)) else 0

theorem inputs_lane (q n : ℕ) (V : ℕ → ℕ) (hn : n ≤ q) (e : ℕ) (he : e ≤ n) :
    inputs q n V (lane q n e) = V e := by
  rw [inputs, (laneParts hn he).1, if_pos he]

theorem rowBill_eq (u b q k n : ℕ) (i j : Bool) (V : ℕ → ℕ) (h : Bool) (t : Fin 4)
    (hb : b ≤ 7) (hq : q ≤ 28) (hk : k+n ≤ q) :
    RetainPacked2752.rowBill u b k n i j V h t =
      RetainPacked2752.bill 5 u b q k i j (inputs q n V) n h t := by
  have entry (e : ℕ) (he : e ∈ range (n+1)) :
      inputs q n V (e+(q+1)*(n-e)) = V e :=
    inputs_lane q n V (by omega) e (Nat.le_of_lt_succ (mem_range.mp he))
  simp only [RetainPacked2752.rowBill, RetainPacked2752.bill, packedAdd, addRange_eq]
  split
  · rename_i hn
    refine sum_congr rfl fun e he => ?_
    have he' := mem_range.mp he
    have eq := (directLane_eq u b k e (n-e) i j h t hb (by omega) (by omega)).trans
      (packedNarrow _ _ _ _ _ _ _ _ _).symm
    rw [entry e he, eq]
  · refine congrArg (· * RetainPacked2752.stretch b k) (sum_congr rfl fun e he => ?_)
    rw [entry e he]

theorem rowCost_eq (u b q n : ℕ) (w : Window) (i j : Bool) (V : ℕ → ℕ)
    (F : RetainPacked2752.Price) (hb : b ≤ 7) (hq : q ≤ 28) (hw : w.k+w.x+n ≤ q)
    (cap : ∀ e ≤ n, V e ≤ 2^590) :
    RetainPacked2752.rowCost u b q n (packedState w) i j V F =
      ∑ e ∈ range (n+1), V e * groupPrice u b q (unpackPrice F) (groupAt q w i j n e) := by
  have small (r : ℕ) : inputs q n V r ≤ 2^590 := by
    unfold inputs
    split
    · exact cap _ (by assumption)
    · exact Nat.zero_le _
  have eq : RetainPacked2752.rowCost u b q n (packedState w) i j V F =
      RetainPacked2752.cost 5 u b q (packedState w) i j (inputs q n V) F n := by
    have good : (packedState w).k+(packedState w).x+n ≤ q := hw
    have hk : (packedState w).k+n ≤ q := by simp only [packedState]; omega
    have bill (h : Bool) (t : Fin 4) :=
      rowBill_eq u b q (packedState w).k n i j V h t hb hq hk
    simp only [RetainPacked2752.rowCost, RetainPacked2752.cost, if_pos good, bill]
  rw [eq, packedCost, evalCost_eq, groupCost _ _ _ _ _ _ _ _ _ hb hq small, if_pos hw]
  refine sum_congr rfl fun e he => ?_
  rw [inputs_lane q n V (by omega) e (Nat.le_of_lt_succ (mem_range.mp he))]

theorem splitCost_eq (u b q n : ℕ) (w : Window) (i j : Bool) (V : ℕ → ℕ)
    (F : RetainPacked2752.Price) (hb : b ≤ 7) (hq : q ≤ 28) (hw : w.k+w.x+n ≤ q)
    (cap : ∀ e ≤ n, V e < 2^1180) :
    RetainPacked2752.splitCost u b q n (packedState w) i j V F =
      ∑ e ∈ range (n+1), V e * groupPrice u b q (unpackPrice F) (groupAt q w i j n e) := by
  have lo (e : ℕ) (_ : e ≤ n) : V e % 2^590 ≤ 2^590 :=
    (Nat.mod_lt _ (by positivity)).le
  have hi (e : ℕ) (he : e ≤ n) : V e / 2^590 ≤ 2^590 := by
    apply Nat.le_of_lt
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact cap e he
  rw [RetainPacked2752.splitCost,
    rowCost_eq u b q n w i j _ F hb hq hw lo,
    rowCost_eq u b q n w i j _ F hb hq hw hi, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [← mul_assoc, ← add_mul, Nat.mod_add_div]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
