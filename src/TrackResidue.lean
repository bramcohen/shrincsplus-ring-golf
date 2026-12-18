import TrackReserve
import Tariff

namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
attribute [local irreducible] edge Joint.read wire lowPos lastBit roll truncated

theorem finalResidue (v : Path) (p : Pattern) (m : realizes v p) (j : ℕ) (hj : j<44)
    (init : p.marks = [] → p.same = true) (hl : p.rest=2*2^j) :
    Joint.read v (43-j)%2049 = finish p.start p.marks := by
  have ok := toWire m
  have r := Joint.residue (wire v).val p.rest p.start p.marks ok.2 (by
    intro h
    have a := ok.1
    rw [if_pos (init h)] at a
    rw [p.width,a,Nat.mod_eq_of_lt (show p.start.val < 2049 by omega)])
  rw [Joint.read,show 44-(43-j)=j+1 by omega,pow_succ 2 j,mul_comm (2^j) 2,←hl]
  exact r

#print axioms finalResidue
end
end Short2755.Primary.Trio.Track
