import ModelFinish
namespace Short2755.Primary.Trio.Track.Sibling
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
open Cert (exactMean)
def oneSide (z : ℚ) (l : List Knot) (j k n : ℕ) :=
  z * grid (exactMean n) (z*secondLaw n) l j *
    (exactMean k * exactMean n / secondLaw n)
def paired (z : ℚ) (l : List Knot) (j k n : ℕ) :=
  if k=0 ∨ n=0 then 0 else if k≤n then oneSide z l j k n else oneSide z l j n k
def terminal (z : ℚ) (h j : ℕ) := Both.rising (fun n => coin n (paired z [] j)) h

def run (f : Curve) : List Knot → Curve
  | [] => f
  | k::l => action (some k) (run f l)

theorem pairStep (z : ℚ) (k : Knot) (l : List Knot) (a b j : ℕ) :
    paired z (k::l) j a b = action (some k) (fun t => paired z l t a b) j := by
  simp only [paired,action]
  split_ifs <;> simp only [oneSide,grid,mul_zero,add_zero] <;> ring

theorem coinStep (z : ℚ) (k : Knot) (l : List Knot) (n j : ℕ) :
    coin n (paired z (k::l) j) =
      action (some k) (fun t => coin n (paired z l t)) j := by
  simp only [coin,pairStep,action,mul_add,sum_add_distrib,add_div]
  congr 1 <;> rw [←mul_div_assoc,mul_sum] <;> apply congrArg (fun v : ℚ => v / 2^n) <;>
    apply sum_congr rfl <;> intros <;> ring

theorem runCap (z : ℚ) (l : List Knot) (n h j : ℕ) (le : n ≤ h) :
    coin n (paired z l j) ≤ run (terminal z h) l j := by
  induction l generalizing j with
  | nil => exact (Both.above _ n).trans (Both.inc _ le)
  | cons k l ih =>
    rw [coinStep,run]
    simp only [action]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (mul_nonneg k.t0 (pow_nonneg rhoP.le _)))
      (mul_le_mul_of_nonneg_left (ih _) (mul_nonneg (sub_nonneg.mpr k.t1) (pow_nonneg rhoP.le _)))

theorem runCover (z : ℚ) (l : List Knot) (n h : ℕ) (le : n ≤ h) :
    coin n (highPair z l) ≤ run (terminal z h) l 0 := runCap z l n h 0 le

#print axioms runCover
end
end Short2755.Primary.Trio.Track.Sibling
