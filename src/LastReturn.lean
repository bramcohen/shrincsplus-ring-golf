import TrackResidue
import TrackStop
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

theorem sideShift (a t : Token) (c : touch a t) (d : child a ≠ child t) :
    ∃ δ : ℤ, (δ=1 ∨ δ= -1 ∨ δ=2 ∨ δ= -2) ∧ shift a t=δ%2049 ∧
      (¬(δ=1 ∨ δ= -1) → pulse a t=Pulse.send) := by
  have p := sideRange t
  rcases leftShift _ _ c d with h|⟨s,h⟩
  · exact ⟨side t,by omega,h,fun f => (f p).elim⟩
  · exact ⟨2*side t,by omega,h,fun _ => s⟩

theorem endStart (x : Phys) (v : Path) (p : Pattern) (m : realizes v p) (n j : ℕ)
    (hn : n+1+j=43) (init : p.marks = [] → p.same = true) (hl : p.rest=2*2^j)
    (c : touch (edge v n) (edge (liftPath x) n))
    (d : child (edge v n) ≠ child (edge (liftPath x) n)) :
    ∃ δ : ℤ, (δ=1 ∨ δ= -1 ∨ δ=2 ∨ δ= -2) ∧
      ((finish p.start p.marks:ℤ)-Joint.read (liftPath x) (43-j))%2049=δ%2049 ∧
      (¬(δ=1 ∨ δ= -1) → pulse (edge v n) (edge (liftPath x) n)=Pulse.send) := by
  have f := finalResidue v p m j (by omega) init hl
  have u := shiftAt v (liftPath x) n (by omega)
  rw [relative,show n+1=43-j by omega] at u
  rw [←reduceSub _ _ _ f,u]
  exact sideShift _ _ c d

#print axioms endStart
end
end Short2755.Primary.Trio.Track
