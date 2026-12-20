import Uniform2754IncompletePrefixSupported
import Uniform2754IncompletePrefixUnionBound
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
namespace Stem.Layout
local instance : DecidableEq Outline := Classical.decEq _

def activePrice (m : ℕ) (w : Outline → ℚ) (o : Outline) :=
  if ∀ z ∈ o.pattern.route, m ≤ z.1 then w o else 0

def pairCost (m q : ℕ) (w : Outline → ℚ) (y : ℤ) (ab : List Spot × List Spot) :=
  ∑ s ∈ returnSets q (ab.1++ab.2), activePrice m w (built y ab s)

theorem enumerateBound (m q L : ℕ) (w : Outline → ℚ) (nn : ∀ o, 0 ≤ w o) :
    ∑ o ∈ supported m q L, w o ≤
      ∑ y ∈ Icc (0:ℤ) (2048-L), ∑ ab ∈ routePairs q L y, pairCost m q w y ab := by
  have pos (o) : 0 ≤ activePrice m w o := by
    unfold activePrice
    split
    · exact nn _
    exact le_rfl
  rw [supported,sum_filter]
  change ∑ o ∈ enumerate q L, activePrice m w o ≤ _
  unfold enumerate
  refine (unionBound _ _ pos).trans (sum_le_sum fun y _ => ?_)
  refine (unionBound _ _ pos).trans (sum_le_sum fun ab _ => ?_)
  exact imageBound _ _ pos

#print axioms enumerateBound
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
