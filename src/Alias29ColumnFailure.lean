import Alias29ColumnOracle
import Alias29ColumnKeygen
namespace Short2755.Primary.RootGame.Alias29.External.Experiment
open Windows RateAudit Finset Counter92 ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 17000
set_option exponentiation.threshold 10000
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.Contest ShrincsGolf

variable (ideal : Algorithms) (player : Player) (Q : ℕ) (D : Finset Query)
open _root_.Alias29.Shortage (TopSites Tape project price Presented offered tr onMiss emptyTop)
structure Search where
  order : Order D
  addresses : SecretKey → Placement D TopSites
  plan : Seed D → Column.Top.Plan Sites

variable {D}
namespace Search
variable (a : Search D)
def patched (z : Seed D) (v : Sites → Ans) (y : Ans) :=
  (a.order.root z.1).install ((a.order.left z.1).install z.2 v) (fun _ => y)
def tape (z : Seed D) (v : Sites → Ans) (y : Ans) :=
  project (a.addresses z.1) (a.patched z v y)
def fee : Pay D := fun z v y => _root_.Alias29.Shortage.price (a.addresses z.1) (a.patched z v y)
def Linked := ∀ z v y pair, pair ∈ offered (tr 3) (a.tape z v y) →
    Presented (a.plan z) (Column.view (Column.map Column.decode v)) pair.1 pair.2

theorem feeNN (z : Seed D) (v : Sites → Ans) (y : Ans) : 0 ≤ a.fee z v y := by
  unfold fee _root_.Alias29.Shortage.price
  split <;> norm_num

theorem chargeFailure : expectedValue (original D) (charged D a.fee) ≤
    ENNReal.ofReal ((1/2^132:ℚ):ℝ) := by
  rw [original,expectedValue_bind]
  refine expectedValue_le_of_le _ ?_
  intro sk
  simp only [expectedValue_bind,expectedValue_pure]
  have p (x : D → Ans) : 0 ≤ umean (Sites → Ans) (fun v => umean Ans (a.fee (sk,x) v)) :=
    umean_nonneg fun v => umean_nonneg (a.feeNN (sk,x) v)
  refine (tableMean D _ p).trans_le ?_
  apply ENNReal.ofReal_le_ofReal
  apply (Rat.cast_le (K:=ℝ)).mpr
  have h := _root_.Alias29.Shortage.transfer (a.addresses sk)
  rw [Placement.pair (a.order.left sk) (a.order.root sk)] at h
  exact h

theorem failed (ok : a.Linked) (z : Seed D) (v : Sites → Ans)
    (e : chosen D a.plan z v = false) (y : Ans) : a.fee z v y = 1 := by
  have m : Column.Top.choose (a.plan z) (Column.view (Column.map Column.decode v)) = none :=
    Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp e)
  have bad := onMiss _ _ (a.tape z v y) (ok z v y) m
  unfold fee _root_.Alias29.Shortage.price
  exact if_pos bad

def total (other : Pay D) : Pay D := fun z v y => a.fee z v y + other z v y

theorem expense (other : Pay D)
    (bound : expectedValue (original D) (charged D other) ≤
      ENNReal.ofReal (Stopped.otherExtras Q:ℝ)) :
    expectedValue (original D) (charged D (a.total other)) ≤
      ENNReal.ofReal (Stopped.extras Q:ℝ) := by
  have p : 0 ≤ Stopped.otherExtras Q := by
    have x : 0 ≤ Stopped.rootRate := by
      unfold Stopped.rootRate Column.Root
      rw [Fintype.card_fin]; decide +kernel
    unfold Stopped.otherExtras Stopped.disorder Stopped.leafRate
    positivity
  rw [Stopped.extras,Rat.cast_add,ENNReal.ofReal_add (Rat.cast_nonneg.mpr p)
    (Rat.cast_nonneg.mpr (by positivity)),add_comm]
  refine le_trans ?_ (add_le_add a.chargeFailure bound)
  rw [←expectedValue_add]
  apply expectedValue_mono
  intro z
  unfold charged total
  simp only [umean_add,Rat.cast_add]
  exact ENNReal.ofReal_add_le
def paid (ok : domain ideal player ⊆ D) (link : a.Linked)
    (other : Pay D) (pos : ∀ z v y, 0 ≤ other z v y)
    (bound : expectedValue (original D) (charged D other) ≤
      ENNReal.ofReal (Stopped.otherExtras Q:ℝ)) :
    Routing ideal player Q D where
  includes := ok
  order := a.order
  plan := a.plan
  loss := a.total other
  pos := fun z v y => add_nonneg (a.feeNN z v y) (pos z v y)
  failure := by
    intro z v e y
    rw [total,a.failed link z v e y]
    exact (chance_ok _ _).2.1.trans (le_add_of_nonneg_right (pos z v y))
  expense := a.expense Q other bound
end Search
#print axioms Search.paid
#print axioms Search.chargeFailure
#print axioms Search.expense
end
end Short2755.Primary.RootGame.Alias29.External.Experiment
