import Uniform2754ChainRadiusProofJointShiftLightTotal
import RetainPackedRankBridge2752
import RetainPackedRows2752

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
set_option exponentiation.threshold 65536

set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

structure GroupKey where
  k : ℕ
  x : ℕ
  tx : ℕ
  rem : ℕ
  tag : ℕ
  n : ℕ
  e : ℕ
  inc : Bool
  seen : Bool
  deriving DecidableEq

def groupAt (q : ℕ) (w : Window) (i j : Bool) (n e : ℕ) : GroupKey :=
  let r := min w.y (q-w.x-(w.k+n))
  ⟨w.k,w.x,w.tx,r,if r=0 then 0 else w.ty,n,e,i,j⟩

def groupPrice (u b q : ℕ) (F : Paired.Duty.Numeric.Kernel) (g : GroupKey) :=
  (den u b)^(q-g.n) * (16*radix b)^(q-(g.k+g.n)) *
    ∑ s ∈ range (g.k+g.n+1), ∑ h : Bool, ∑ t : Fin 4,
      slicedWord 5 u b g.k g.e (g.n-g.e) s g.inc g.seen h t *
        F h true ⟨s,g.k+g.n-s,g.x,g.rem,if s=g.k+g.n then 0 else t.val,g.tx,g.tag⟩

private theorem factorDot (a c n : ℕ) (v : ℕ → ℕ)
    (f : ℕ → ℕ → Bool → Fin 4 → ℕ) (G : ℕ → Bool → Fin 4 → ℕ) :
    a * (∑ s ∈ range c, ∑ h, ∑ t, (∑ e ∈ range n, v e * f e s h t) * G s h t) =
    ∑ e ∈ range n, v e * (a * ∑ s ∈ range c, ∑ h, ∑ t, f e s h t * G s h t) := by
  have swap :
      (∑ s ∈ range c, ∑ h, ∑ t, (∑ e ∈ range n, v e * f e s h t) * G s h t) =
      ∑ e ∈ range n, ∑ s ∈ range c, ∑ h, ∑ t, v e * f e s h t * G s h t := by
    symm
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun t _ => (Finset.sum_mul _ _ _).symm
  rw [swap, Finset.mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_left_comm (v e) a]
  simp only [Finset.mul_sum, mul_assoc]

theorem groupCost (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (F : Paired.Duty.Numeric.Kernel) (n : ℕ) (hb : b ≤ 7) (hq : q ≤ 28)
    (hm : ∀ r, M r ≤ 2^590) :
    vectorCost 5 u b q w i j M F n =
      if w.k+w.x+n ≤ q then
        ∑ e ∈ range (n+1), M (lane q n e) * groupPrice u b q F (groupAt q w i j n e)
      else 0 := by
  rw [vectorCostEq _ _ _ _ _ _ _ _ _ _ (by decide) hb hq hm]
  unfold slicedCost
  split
  · exact factorDot _ _ _ (fun e => M (lane q n e))
      (fun e s h t => slicedWord 5 u b w.k e (n-e) s i j h t)
      (fun s h t => F h true (Paired.Duty.fullStep w q (w.k+n) s
        (if s=w.k+n then 0 else t.val)))
  · rfl

/-- Group only after reading each incoming digit. The combined weights
are ordinary naturals and have no per-digit side condition. -/
theorem groupMerge {α : Type*} (u b q : ℕ) (F : Paired.Duty.Numeric.Kernel)
    (S : Finset α) (key : α → GroupKey) (weight : α → ℕ) :
    (∑ a ∈ S, weight a * groupPrice u b q F (key a)) =
      ∑ g ∈ S.image key, (∑ a ∈ S with key a = g, weight a) * groupPrice u b q F g := by
  rw [← sum_fiberwise_of_maps_to (s := S) (t := S.image key) (g := key)
    (fun _ h => mem_image_of_mem _ h)]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [(mem_filter.mp ha).2]

theorem groupOrdinary (u b q : ℕ) (w : Window) (i j : Bool)
    (F : Paired.Duty.Numeric.Kernel) (n : ℕ) (hu : u ≤ 64) (hb : b ≤ 7)
    (hq : q ≤ 28) (hw : valid w q) :
    vectorCost 5 u b q w i j (incomingWord u b q w) F n =
      if w.k+w.x+n ≤ q then
        ∑ e ∈ range (n+1), incomingWord u b q w (lane q n e) *
          groupPrice u b q F (groupAt q w i j n e)
      else 0 := groupCost _ _ _ _ _ _ _ _ _ hb hq (small q u b w hq hu hw)

theorem groupYoung (u b q : ℕ) (y : Marked) (V : ℕ)
    (F : Paired.Duty.Numeric.Kernel) (n : ℕ) (hb : b ≤ 7)
    (hq : q ≤ 28) (hy : y ∈ (allMarked q).image young) :
    vectorCost 5 u b q (Paired.Duty.start y) false false (incoming q u b 14 y V) F n =
      if (Paired.Duty.start y).k+(Paired.Duty.start y).x+n ≤ q then
        ∑ e ∈ range (n+1), incoming q u b 14 y V (lane q n e) *
          groupPrice u b q F (groupAt q (Paired.Duty.start y) false false n e)
      else 0 := groupCost _ _ _ _ _ _ _ _ _ hb hq (incomingSmall q u b y V hq hy)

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
