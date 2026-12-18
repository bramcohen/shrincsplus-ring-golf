import SiblingRanks
namespace Short2755.Primary.Trio.Track.Sibling
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
open Block
attribute [local instance] records population
attribute [local irreducible] edge lowPos lastBit roll token priceOne
variable (i : Fin 31) (x : Phys) (B : Helpers i)
def factor : Factor := fun t d =>
  umean (Column i) (fun w => jump (select i x B (slotAt t) w) d)
theorem series (g : Curve) (n t j : ℕ) (hj : j≤242) :
    avg (select i x B) g (order t n) j = expansion (factor i x B) g n t j := by
  induction n generalizing t j with
  | zero => exact (baseSeries _ _ _ _ hj).symm
  | succ n ih =>
    rw [order,avg,consSeries]
    simp_rw [select,unfoldAction]
    rw [umean_sum]
    apply sum_congr rfl
    intro d _
    rw [umean_mul_right,ih _ _ (min_le_left _ _)]
    rfl

def value := expansion (factor i x B) (last i x B) 14 0 0
theorem valueNN : 0 ≤ value i x B := by
  unfold value expansion
  apply sum_nonneg
  intro d _
  apply mul_nonneg (prod_nonneg fun _ _ => umean_nonneg fun _ => jumpNN _ _)
  unfold last terminal
  exact le_trans (show 0 ≤ Both.rising _ 0 by rw [Both.rising]; exact le_max_left _ _)
    (Both.inc _ (Nat.zero_le _))

theorem averageCap (h : load i ≤ 18) :
    umean (Matrix (load i)) (fullScore i FullGuard.keep x B) ≤ value i x B := by
  unfold value
  rw [←series i x B _ 14 0 0 (by decide),orderAll,←columnDP _ _ _ ordered.1]
  exact umean_mono fun R => physical i x B R h

def bill (seven : Bool) := ∑ a : Item i x, value i x (paths i x a) *
  ∏ j, priceOne x (paths i x a j) seven

theorem billCap (h : load i ≤ 18) (seven : Bool) (ht : ordinaryTarget x seven) :
    ordinaryBill i x seven ≤ bill i x seven := by
  unfold ordinaryBill bill
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_right (max_le (valueNN _ _ _) (averageCap _ _ _ h))
  exact prod_nonneg fun j _ => (lawNN _).trans (recorded _ _ ht _)
#print axioms billCap
end
end Short2755.Primary.Trio.Track.Sibling
