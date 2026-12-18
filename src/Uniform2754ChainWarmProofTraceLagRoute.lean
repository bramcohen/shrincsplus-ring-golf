import Uniform2754ChainWarmProofTraceLagKernel
import Uniform2754ChainWarmProofTraceLagLate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Forward.RoundedRates.Send
namespace Sleep
open Send.Shared
open WarmCore.Intake.Light
open WarmCore.Token (accumulate comb)
open Assignment

theorem accumulated (f : ℕ → ℕ) (n : ℕ) : accumulate f n = ∑ i ∈ range n,f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [accumulate,ih,sum_range_succ]

theorem chooseExact (n k : ℕ) : comb n k = n.choose k := by
  induction k with
  | zero => simp [comb]
  | succ k h =>
    rw [comb,h,← Nat.choose_succ_right_eq,Nat.mul_div_cancel]
    omega

theorem selectLast (n b a c v w : ℕ) :
    (∑ i ∈ range (b+1), v*b.choose i * (if a+c+i=n then w else 0)) =
      if a+c ≤ n ∧ n-(a+c) ≤ b then v*b.choose (n-(a+c))*w else 0 := by
  split
  next h =>
    rw [sum_eq_single_of_mem (n-(a+c)) (mem_range.mpr (by omega)),if_pos (by omega)]
    intro i _ hi
    rw [if_neg (by omega : ¬ a+c+i=n),mul_zero]
  next h =>
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    rw [if_neg (by omega : ¬ a+c+i=n),mul_zero]

def totalOf (z : Turn) := z.1+z.2.1+(z.2.2.1+z.2.2.2.1)+z.2.2.2.2

theorem routeEq (s : Marked) (b n : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ) :
    Lag.route s.base.two s.base.three s.two s.three b n f =
      ∑ z ∈ Send.allowed s b, edge s b z *
        (if totalOf z = n then f (z.1+z.2.1) z.1 (z.2.2.1+z.2.2.2.1) z.2.2.1 else 0) := by
  simp only [Lag.route,Send.allowed,accumulated,chooseExact,sum_product,totalOf,edge]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  split
  · apply sum_congr rfl
    intro z _
    apply sum_congr rfl
    intro w _
    exact (selectLast n b (u+v) (z+w) _ (f (u+v) u (z+w) z)).symm
  next h =>
    symm
    apply sum_eq_zero
    intro z _
    apply sum_eq_zero
    intro w _
    exact (selectLast n b (u+v) (z+w) _ (f (u+v) u (z+w) z)).trans (if_neg (by omega))

theorem slotsEq (L : List Packet) : Lag.slots L = size L := by
  induction L with
  | nil => rfl
  | cons a L h => rw [Lag.slots,h];rfl

theorem polyEq (L : List Packet) (a : ℕ) : Lag.poly L a = coeff L a := by
  induction L generalizing a with
  | nil => rfl
  | cons x L h => simp only [Lag.poly,coeff,accumulated,chooseExact,h]

theorem agingEq (N r A o D p lag : ℕ) :
    Lag.aging N r A o D p lag = if lag ≤ r then
      ageCoeff (recent r A) (distant N r o D) p (r-lag) else 0 := by
  unfold Lag.aging ageCoeff recent distant
  simp only [polyEq,slotsEq]
  split_ifs <;> first | rfl | tauto

#print axioms routeEq
#print axioms agingEq

theorem boundShare (d : Fin 4) (five four : ℕ) :
    oldBound (shareD d) five four = if d.val ≤ 1 then five+four else five := by
  unfold shareD oldBound
  split <;> simp

theorem lateRawEq (q : ℕ) (d : Fin 4) (r : Marked) (p a h lag : ℕ) :
    Lag.late q r.base.lit r.base.one r.base.two r.base.three r.one r.two r.three
      p lag a h d.val = lateNumerator q d r p a h lag := by
  let w := r.step 0 0 0 0 0
  have hs : w.base.size = r.base.lit+r.base.one+r.base.two := by
    simp [w,Marked.step,Counts.advance,Counts.size]
  let f := fun t u b z : ℕ =>
    if t=h then
      let i := r.base.one-t
      let N := q-(r.base.lit+a)
      let o := min (N-i) (if d.val≤1 then r.base.two-b+r.base.three else r.base.two-b)
      let D := min o (if d.val≤1 then r.two-z+r.three else r.two-z)
      Lag.aging N i (r.one-u) o D p lag
    else 0
  have hh := routeEq w (q-w.base.size) a f
  have hm : Lag.late q r.base.lit r.base.one r.base.two r.base.three r.one r.two r.three
      p lag a h d.val = Lag.route w.base.two w.base.three w.two w.three (q-w.base.size) a f := by
    rw [hs]
    simp only [w,Marked.step,Counts.advance,Nat.sub_zero]
    rfl
  rw [hm,hh]
  apply sum_congr rfl
  intro z _
  congr 1
  simp only [f,ageTerm,issue,receipt,ages,boundShare,agingEq,totalOf]
  split
  next hn =>
    rw [hn]
    split_ifs <;> first | rfl | tauto
  next hn =>
    rw [if_neg (fun a => hn a.1)]

#print axioms lateRawEq
