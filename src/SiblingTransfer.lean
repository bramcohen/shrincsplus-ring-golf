import SiblingLane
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
attribute [local irreducible] edge lastBit roll token priceOne echo
variable (i : Fin 31) (x : Phys)
def pathOf (a : Item i x) := pairedLane i x (paths i x a)
def alternatives := univ.image (pathOf i x)
def group (l : Lane) := univ.filter (fun a => pathOf i x a = l)
def unitCost (seven : Bool) (a : Item i x) :=
  value i x (paths i x a) * ∏ j, priceOne x (paths i x a j) seven
def weights (seven : Bool) (l : Lane) (d : Shifts 14) :=
  ∑ a ∈ group i x l, (∏ j, priceOne x (paths i x a j) seven) *
    productTerm (factor i x (paths i x a)) 14 0 d
def lastCurve := terminal (Trio.base i)

theorem positive (h j : ℕ) : 0 ≤ lastCurve i h j := by
  unfold lastCurve terminal
  exact le_trans (show 0 ≤ Both.rising _ 0 by rw [Both.rising]; exact le_max_left _ _)
    (Both.inc _ (Nat.zero_le _))

theorem grouped (seven : Bool) (l : Lane) :
    (∑ a ∈ group i x l, unitCost i x seven a) =
      ∑ d : Shifts 14, weights i x seven l d * lastCurve i (l 13).output (clipped 14 0 d) := by
  simp only [weights,sum_mul]
  rw [sum_comm (s:=univ (α:=Shifts 14))]
  apply sum_congr rfl
  intro a ha
  have e : pathOf i x a=l := (mem_filter.mp ha).2
  have t : (l 13).output = (contacts i x (paths i x a)).card := by rw [←e];rfl
  rw [unitCost,value,expansion,sum_mul,t]
  apply sum_congr rfl
  intro d _
  unfold last lastCurve
  ring

theorem transfer (hi : layer i=0) (small : load i ≤ 18) (seven : Bool) (w : Kernel)
    (target : ordinaryTarget x seven)
    (cost : ∀ l ∈ alternatives i x, ∀ d, weights i x seven l d ≤ tableWeight i seven w l d) :
    ordinaryBill i x seven ≤ Block.total (load i) seven w (lastCurve i) := by
  have ok (l) (hl : l ∈ alternatives i x) : legal (load i) l := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hl
    exact legalPair i x _ hi target
  apply (billCap i x small seven target).trans
  apply le_trans _ (evaluate _ _ _ _ (positive i) _ ok)
  have e : bill i x seven = ∑ l ∈ alternatives i x, ∑ a ∈ group i x l, unitCost i x seven a :=
    (sum_fiberwise_of_maps_to (fun a h => mem_image_of_mem (pathOf i x) h) (unitCost i x seven)).symm
  rw [e]
  apply sum_le_sum
  intro l hl
  rw [grouped,tableIdentity]
  exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (cost l hl d) (positive i _ _)
#print axioms transfer
end
end Short2755.Primary.Trio.Track.Sibling
