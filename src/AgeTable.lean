import LastGap
import Cohort
import Signal
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

attribute [local irreducible] edge Joint.read wire lowPos lastBit

def start (r : ℕ) := if r=0 then 0 else if r=1 then 4 else if r=2 then 7 else 3*r+2

theorem schedule (r : ℕ) (h : r < 14) :
    offset r=start r ∧ offset (r+1)=start (r+1) ∧ 3 ≤ width 16 r ∧ width 16 r ≤ 4 := by
  have u : ∀ t < 14, offset t=start t ∧ offset (t+1)=start (t+1) ∧
      3 ≤ width 16 t ∧ width 16 t ≤ 4 := by decide +kernel
  exact u r h

theorem ages (r s n j : ℕ) (hr : r<s) (hs : s < 14)
    (prev : offset r ≤ n ∧ n < offset (r+1))
    (later : offset s ≤ n+1+j ∧ n+1+j < offset (s+1)) :
    (s-r≤2 → j≤8 ∨ n=0 ∧ j=9) ∧ (5≤ s-r → 11≤j) ∧
    (s=13 → (s-r=1 → j≤4) ∧ (s-r=2 → j≤7) ∧ (3≤ s-r → 6≤j)) := by
  rw [(schedule _ (hr.trans hs)).1,(schedule _ (hr.trans hs)).2.1] at prev
  rw [(schedule _ hs).1,(schedule _ hs).2.1] at later
  have bounds (i : ℕ) : 3*i ≤ start i ∧ start i ≤ 3*i+2 ∧
      (0 < i → 3*i+1 ≤ start i) ∧ (3 ≤ i → start i=3*i+2) := by
    unfold start; split_ifs <;> omega
  have a := bounds r
  have b := (bounds (r+1)).2.1
  have c := (bounds s).1
  have d := (bounds (s+1)).2.1
  have u := (bounds s).2.2.2
  omega
#print axioms ages
end
end Short2755.Primary.Trio.Track
