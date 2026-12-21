import Uniform2754IncompleteD1Coarse
import Uniform2754IncompleteForestCharges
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
open Forest
open _root_.Uniform2754.GridCalc (forestPrice)

def wholeNode (q t L c r e b : ℕ) :=
  Forest.replay L b (markerGap q t L b) (fun i => (forestPrice 8 e i.1 : ℚ)) c (-1) 0 false r

theorem coarseGap (q t L b : ℕ) (hb : b < Secondary.height t L) :
    markerGap q t L (b+1) / 2 = markerGap q t L b := by
  unfold markerGap
  rw [Int.ediv_ediv_of_nonneg (by have := size_pos (Secondary.height t L-(b+1)); omega),
    mul_comm _ (2:ℤ),←size_succ,show Secondary.height t L-(b+1)+1 =
      Secondary.height t L-b by omega]

theorem difference (q t L c r e b : ℕ) (hb : b < Secondary.height t L) :
    nodeBill L (b+1) c r (markerGap q t L (b+1)) e =
      wholeNode q t L c r e (b+1) - wholeNode q t L c r e b := by
  have a := replaySplit L (markerGap q t L (b+1)) b
    (fun i => (forestPrice 8 e i.1 : ℚ)) c (-1) 0 r
  rw [mul_zero,coarseGap _ _ _ _ hb,show (-1:ℤ)/2 = -1 by decide] at a
  unfold nodeBill wholeNode
  rw [←a]
  ring

theorem nodeSum (q t L c r e b : ℕ) (pos : 0 < c) (hb : b ≤ Secondary.height t L) :
    ∑ j ∈ range b, nodeBill L (j+1) c r (markerGap q t L (j+1)) e =
      wholeNode q t L c r e b := by
  induction b with
  | zero =>
    rw [sum_range_zero,wholeNode]
    cases c with
    | zero => omega
    | succ c =>
      rw [Forest.replay]
      symm
      apply sum_eq_zero
      intro z hz
      have age := ((slotsMem _).mp (mem_filter.mp hz).1).1
      omega
  | succ b ih =>
    rw [sum_range_succ,ih (by omega),difference _ _ _ _ _ _ _ hb]
    ring

#print axioms nodeSum
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
