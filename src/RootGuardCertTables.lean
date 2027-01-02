import Mathlib.Tactic.Eval
import RootGuardCertMoments
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert
open ShrincsGolfCandidate.CodeW Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
abbrev Mask := Bool × Bool × Bool
def choose3 (m : Mask) (a b c : Bool) : ℕ :=
  if (!m.1 || a) && (!m.2.1 || b) && (!m.2.2 || c) then 1 else 0
def freq (m : Mask) (t h : List ℕ) : ℕ :=
  let x := t.getD 0 0
  let y := t.getD 1 0
  let z := t.getD 2 0
  let a := h.getD 0 0
  let b := h.getD 1 0
  let c := h.getD 2 0
  choose3 m (decide (x > a)) (decide (y > b)) (decide (z > c)) +
  choose3 m (decide (x > a)) false (!(decide (z=0 ∧ b=12))) +
  2 * choose3 m false true true
def wr := (cwList (caps 14) (roundE 14)).zip (roundWt 14)
def col (m : Mask) (x : List ℕ) : ℕ := (wr.map fun h => h.2 * freq m x h.1).sum
def data (m : Mask) := wr.map fun p => (p.2,col m p.1)
def c1 : List (ℕ × ℕ) := eval% data (true,false,false)
theorem d1 : data (true,false,false) = c1 := by decide +kernel
def c2 : List (ℕ × ℕ) := eval% data (false,true,false)
theorem d2 : data (false,true,false) = c2 := by decide +kernel
def c3 : List (ℕ × ℕ) := eval% data (true,true,false)
theorem d3 : data (true,true,false) = c3 := by decide +kernel
def c4 : List (ℕ × ℕ) := eval% data (false,false,true)
theorem d4 : data (false,false,true) = c4 := by decide +kernel
def c5 : List (ℕ × ℕ) := eval% data (true,false,true)
theorem d5 : data (true,false,true) = c5 := by decide +kernel
def c6 : List (ℕ × ℕ) := eval% data (false,true,true)
theorem d6 : data (false,true,true) = c6 := by decide +kernel
def c7 : List (ℕ × ℕ) := eval% data (true,true,true)
theorem d7 : data (true,true,true) = c7 := by decide +kernel
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert
