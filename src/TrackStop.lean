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

theorem reduceSub (a b c : ℕ) (h : a%2049=b) :
    ((a:ℤ)-c)%2049=((b:ℤ)-c)%2049 := by omega

theorem endStop (x : Phys) (y : ℕ) (eq : y=wanted x ∨ y=other x) :
    ∃ e : ℤ, (-1≤e ∧ e≤1) ∧ ((Joint.read (liftPath x) 43:ℤ)-y)%2049=e%2049 := by
  have u : Joint.read (liftPath x) 43%2049=wanted x := by
    rw [wanted,←(Prod.mk.inj (rawEnd (liftPath x))).1,edge]
  rw [reduceSub _ _ _ u]
  rcases eq with rfl|rfl
  · exact ⟨0,by norm_num,by rw [sub_self]⟩
  · obtain ⟨e,h,k,s⟩ := difference x
    exact ⟨e,⟨h,k⟩,s⟩

#print axioms endStop
end
end Short2755.Primary.Trio.Track
