import Uniform2754OrdinaryHistoryProbePickSlots
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

open Paired Wide.History2754.Witness
variable (q z : ℕ) (r : H → Choice) (b : H → Run) (m : Paired.Mask) (U : Finset H)
  (k : Fin 4) (x : Row H 8) (rule : Rules) (n : ℕ)

def glue (a c : Finset (Wide.History2754.Plan H × ℚ)) :=
  let s := (a ×ˢ c).filter agree
  (s.image unionOf).image (pool s)

def lateSlots (ds : List (Fin 4)) := ds.filter (fun d => decide (Wide.deficient b 8 x d))
def earlySlots (ds : List (Fin 4)) := ds.filter (fun d => decide (d ∈ Witness.suffix m k))

def later (ds : List (Fin 4)) := stackRun ceilingDepth
  (fun d => floorDue q z d (Fintype.card H)) rule n (univ.filter fun i => b i=.dark) (lateSlots b x ds)

def sooner (ds : List (Fin 4)) := stackRun (fun _ => 8)
  (fun d => laterDue q z d r) rule n (openOwners (Witness.block U r) b) (earlySlots m k ds)

theorem priceLate (ds : List (Fin 4)) :
    (retain8 q z b x rule n ds).choices=(later q z b x rule n ds).choices := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [retain8,later,lateSlots,List.filter_cons]
    by_cases h : Wide.deficient b 8 x d
    · rw [dif_pos h,if_pos (decide_eq_true h),stackRun]
      exact congrArg (glue (late q z b x d h rule n).choices) ih
    rw [dif_neg h,if_neg (by simpa using h)]
    exact ih

theorem priceEarly (ds : List (Fin 4)) :
    (retain7 q z r b m U k rule n ds).choices=(sooner q z r b m U k rule n ds).choices := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [retain7,sooner,earlySlots,List.filter_cons]
    by_cases h : d ∈ Witness.suffix m k
    · rw [dif_pos h,if_pos (decide_eq_true h),stackRun]
      exact congrArg (glue (early q z r b m U k d h rule n).choices) ih
    rw [dif_neg h,if_neg (by simpa using h)]
    exact ih

#print axioms priceEarly
#print axioms priceLate
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
