import GuardMoments
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert
open ShrincsGolfCandidate.CodeW Finset
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000

def covers (x y : List ℕ) : ℕ :=
  let u := x.getD 0 0
  let v := x.getD 1 0
  let w := x.getD 2 0
  let a := y.getD 0 0
  let b := y.getD 1 0
  let c := y.getD 2 0
  (if u ≤ a ∧ v ≤ b ∧ (w ≤ c ∨ w = 0 ∧ b = 12) then 1 else 0) +
    (if u ≤ a ∧ w = 0 ∧ b = 12 then 1 else 0)

def hits (y : List ℕ) := ((words 14).map fun x => covers x y).sum

def total (k : ℕ) := ((words 14).map fun y => (hits y)^k).sum

theorem pair : total 1 = 637 ∧ total 2 = 1773 := by decide +kernel
#print axioms pair
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert
