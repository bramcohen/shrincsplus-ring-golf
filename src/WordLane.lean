import WordSeries
import WordOutput
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
attribute [local instance] records population
attribute [local irreducible] paths fibre amount priceOne physicalFactor

variable (i : Fin 31) (x : Phys) (seven : Bool) (w : Kernel) (l : Lane)
def actualWeight (a : Item i x) (d : Shifts 14) :=
  (∏ j, priceOne x (paths i x a j) seven) *
    productTerm (physicalFactor i x (paths i x a)) 14 0 d

def pathWeight (d : Shifts 14) :=
  ∑ a ∈ fibre i x l, actualWeight i x seven a d

def tableWeight (d : Shifts 14) :=
  startCount (load i) (entry l) * productTerm (boundFactor (load i) seven w l) 14 0 d

variable (last : ℕ → Curve)
theorem groupedIdentity (hi : layer i=0) (nn : ∀ n j, 0 ≤ last n j) :
    groupedBill i x last seven l =
      ∑ d : Shifts 14, pathWeight i x seven l d * last (l 13).output (clipped 14 0 d) := by
  simp only [groupedBill,pathWeight,sum_mul]
  rw [sum_comm (s:=univ (α:=Shifts 14))]
  apply sum_congr rfl
  intro a ha
  rw [amountExact _ _ hi last nn seven l a ha,←orderAll,
    physicalSeries _ _ _ _ _ _ _ (by decide),expansion,sum_mul]
  apply sum_congr rfl
  intro d _
  unfold actualWeight
  ring

theorem tableIdentity :
    charge (load i) seven w last l =
      ∑ d : Shifts 14, tableWeight i seven w l d * last (l 13).output (clipped 14 0 d) := by
  rw [charge,chargeSeries _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by omega),expansion,mul_sum]
  apply sum_congr rfl
  intro d _
  rw [tableWeight,mul_assoc]

theorem laneBound (hi : layer i=0) (nn : ∀ n j, 0 ≤ last n j)
    (cost : ∀ d : Shifts 14, pathWeight i x seven l d ≤ tableWeight i seven w l d) :
    groupedBill i x last seven l ≤ charge (load i) seven w last l := by
  rw [groupedIdentity _ _ _ _ _ hi nn,tableIdentity]
  exact sum_le_sum (fun d _ => mul_le_mul_of_nonneg_right (cost d) (nn _ _))

theorem transferShifts (hi : layer i=0) (h : ordinaryTarget x seven)
    (nn : ∀ n j, 0 ≤ last n j)
    (cost : ∀ r ∈ lanes i x, ∀ d : Shifts 14,
      pathWeight i x seven r d ≤ tableWeight i seven w r d) :
    exactBill i x last ≤ total (load i) seven w last :=
  transfer seven w last i x h nn (fun r hr => laneBound _ _ _ _ _ _ hi nn (cost r hr))

#print axioms groupedIdentity
#print axioms tableIdentity
#print axioms transferShifts
end
end Short2755.Primary.Trio.Track.Block
