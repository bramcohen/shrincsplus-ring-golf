import WholeChoice
namespace Short2755.Primary.RootGame.CellChoice
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert RootBudget
open Grid.Join.CoverageSplit.RootInactive (both)
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open Grid.Join.CoverageSplit.Ledger
open Grid.Join.CoverageSplit.Ledger.Terminal (split)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000
set_option exponentiation.threshold 10000

abbrev Order := ∀ i : Fin 31, (split i).B → List (Fin 512)

def level (i : Fin 31) (b : (split i).B) : List (Fin 512) → Fin 512 → ℚ
  | [] => fun _ => 2*d .equal
  | j::tail =>
    let prev := level i b tail
    let residual := 2*d .equal - ∑ k ∈ univ.erase j,
      umean (split i).A (fun a => min (fundsAt (split i) b k a) (max 0 (prev k)))
    fun k => if k=j then residual else prev k

def sweep (o : Order) : RootIndividual.Rule := fun i b j x =>
  min x (max 0 (level i b (o i b).reverse j))

theorem sweepValid (o : Order) : RootIndividual.Valid (sweep o) := by
  intro i b j x hx
  exact ⟨le_min hx (le_max_left _ _),min_le_left _ _⟩

def trimmedCap (o : Order) (i : Fin 31) := min (ceiling i) (localCost (sweep o) i)
theorem swept (z : Row → ℚ) (o : Order) :
    both tightG price + z tightG ≤ ledger pulseAmount (trimmedCap o) z :=
  choose z pulseAmount _ (modelPrices pulsePrices)
    (fun i _ => le_min (whole i) (validRule _ (sweepValid o) i))

#print axioms swept
end
end Short2755.Primary.RootGame.CellChoice
