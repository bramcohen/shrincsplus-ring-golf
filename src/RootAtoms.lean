import NewRoutes
namespace Short2755.Primary.Grid.Join.CoverageSplit.RootPrice
open ShrincsGolfCandidate.CodeW Finset Shared RepairPool Windows Credit Coverage Measure
open scoped Classical
noncomputable section
set_option maxHeartbeats 7000000
variable (k : ℕ) {q : ℕ} (H : Fin q → Choice)
def score (t : Choice) : ℚ :=
 if passes (16*2^k) (Set.range H) t then scale * ((slot k : ℚ)/Zm) else 0
def amount := umean Choice (score k H)
variable (classify : Choice → Option Bool)
def selected (p : Pth (16*2^k)) (b : Bool) : ℚ :=
 umean Choice (fun t => if classify t = some b ∧ route k t = p then score k H t else 0)
structure Allocation where
 item : Pth (16*2^k) → Item (slot k) q
 direct : ∀ p, selected k H classify p false ≤ (item p).pair.direct.value
 repairs : ∀ p, selected k H classify p true ≤ (item p).pair.extra.value
variable (a : Allocation k H classify) (ok : eligible (slot k) q) (w : ℚ) (hw : 0 ≤ w)
end
end Short2755.Primary.Grid.Join.CoverageSplit.RootPrice
