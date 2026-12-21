import Uniform2754IncompleteD1LargeReplay
import Uniform2754IncompleteD1Telescope
import Uniform2754IncompleteD1Exact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

theorem markerLarge (q t L c b r e : ℕ) : Large (markerValues q t L c b r e) := by
  have h := bigNode L b c r (markerGap q t L b) e
  have a : (markerValues q t L c b r e : ℚ) =
      nodeBill L b c r (markerGap q t L b) e := max_eq_left h.nn
  rcases h with h|h
  · left
    apply NNRat.coe_injective
    rw [a,h,NNRat.cast_zero]
  right
  apply (NNRat.cast_le (K:=ℚ)).mp
  rw [a,NNRat.cast_one]
  exact h

def wholeMarks (q t L c b r : ℕ) :=
  chord Terminal.grid r (fun e => nonnegPart (wholeNode q t L c r e b))

theorem groupedNodes (q t L c b r : ℕ) (pos : 0 < c) (hb : b ≤ Secondary.height t L) :
    trim * ∑ j ∈ range b, chord Terminal.grid r (markerValues q t L c (j+1) r) ≤
      wholeMarks q t L c b r := by
  refine (trimChord (range b) r (fun j => markerValues q t L c (j+1) r)
    (fun j _ e => markerLarge _ _ _ _ _ _ _)).trans ?_
  unfold wholeMarks
  apply le_of_eq
  congr 1
  funext e
  apply NNRat.coe_injective
  rw [NNRat.cast_sum]
  change _ = max _ 0
  rw [←nodeSum _ _ _ _ _ _ _ pos hb]
  have nn (j : ℕ) := (bigNode L (j+1) c r (markerGap q t L (j+1)) e).nn
  rw [max_eq_left (sum_nonneg fun j _ => nn j)]
  exact sum_congr rfl fun j _ => max_eq_left (nn j)

#print axioms groupedNodes
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
