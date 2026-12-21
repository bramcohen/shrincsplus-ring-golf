import Uniform2754IncompleteSideReplayMirror
import Uniform2754IncompleteRateReverse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout


def oneSide (m q L h c : ℕ) (p : ℚ) (b : ℕ → Spot → ℚ) (g y : ℤ) :=
  sideReplay (intervals.side y) (slotsHere 1 11) g y
    (unitFee m p (scalarBonus L h c b p y)) (q+2) (-1) 0

theorem sameSide (m q L h c : ℕ) (p : ℚ) {b : ℤ → ℕ → Spot → ℚ}
    (nn : ∀ y i z, 0 ≤ b y i z) :
    unitTotal m q L p (byStart L h c b p) =
      ∑ y ∈ Icc (0:ℤ) (2048-L),
        oneSide m q L h c p (b y) ((L:ℤ)-1) y *
        oneSide m q L h c p (reverseThreshold (b y)) L (2048-y-L) := by
  unfold unitTotal
  refine sum_congr rfl fun y _ => ?_
  apply congrArg (oneSide m q L h c p (b y) ((L:ℤ)-1) y * ·)
  unfold rightBill oneSide
  apply mirroredReplay
  intro u hu
  have age := ((slotsMem u).mp hu).1
  simp only [unitFee,byStart,reflectedBasic,show (reflectSpot u).1 = u.1 by rfl,
    reflectedBonus L h c p y (b y) u age (nn y c u)]

#print axioms sameSide
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
