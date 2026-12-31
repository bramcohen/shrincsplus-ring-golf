import Alias29PortAll
import Alias29SearchMoment
import Alt131
import Alias29Cycles
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Alias29ColumnTop
import Alias29ColumnExchange
namespace Alias29.Shortage
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External.Experiment
open ShrincsGolfCandidate.CodeW Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 14000
set_option exponentiation.threshold 10000
def Address : Shp → Type
 | tip _ => Empty
 | join _ _ l r => (Address l ⊕ Inp Node l) ⊕ (Address r ⊕ Inp Node r)
instance addrFin : ∀ s, Fintype (Address s)
 | tip _ => inferInstanceAs (Fintype Empty)
 | join _ _ l r =>
   letI := addrFin l
   letI := addrFin r
   inferInstanceAs (Fintype ((Address l ⊕ Inp Node l) ⊕ (Address r ⊕ Inp Node r)))
theorem bridgePr {A : Type} [Fintype A] (P : A → Prop) :
  (umean A (fun t => if P t then (1:ℚ) else 0):ℝ) = pr P := by
 rw [pr_card,umean,Rat.cast_div,Rat.cast_natCast,←sum_filter]
 simp
variable {D : Type} [Fintype D] [DecidableEq D]
abbrev TopSites := Address (tr 3)
end
end Alias29.Shortage
