import Uniform2754TransportRank
namespace Uniform2754.Menu.Transport
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 550
variable {D I S : Type} [Fintype D] [DecidableEq D]
def original (t : Prefix D I S) (i : D) :=
 (t.marks i).a.val (t.marks i).d (t.marks i).a.selected
theorem admitted (t : Prefix D I S) : original t ∈ box t.excluded := by
 apply Fintype.mem_piFinset.mpr
 intro i
 simp [allowed,original,Prefix.excluded,Mark.excluded,Site.rivals]
namespace QueueSite.Layout
variable {K : Type} [Fintype K] [DecidableEq K]
variable (w : Layout K) (a : K → Accepted) (u : Setup K S)
def ownerSlice (covers : ∀ j, w.addr a j ∈ ((w.build a u).trace (original (w.build a u))).2) :=
 w.slice a u _ (admitted _) covers
end QueueSite.Layout
end
end Uniform2754.Menu.Transport
