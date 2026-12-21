import Uniform2754IncompleteD1MaskDot
import Uniform2754IncompleteD1RouteRow
import Uniform2754IncompleteD1RouteShape
import Uniform2754IncompleteD1SplitClass

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit guard)
set_option Elab.async false

theorem openLayer {r : Row} {t : ℕ} (op : closing r t = false)
    (p : Price) (f : State → ℚ) (source : State) (a : ℕ)
    (ha : a ≤ activeLimit (t%4)) (le : a ≤ (source.reset r t).center)
    {w x b : ℕ} (pad : 12+b ≤ w) (src : _root_.Uniform2754.SideEval.Wide.guard w (maskDict (t%4) a).length b x = true) :
    let s := source.reset r t
    let ms := maskDict (t%4) a
    (∑ l ∈ range ms.length, (digit w l x : ℚ) * step p r t f (masked source (ms.getD l {}))) =
      ∑ h ∈ range (a+1), binomial (s.center-a) (fun j =>
        ((uniformMoves r t s (j+h)).map fun v =>
          (v.weight : ℚ) / 2^v.shift * openOut r t f s a h w x v).sum) := by
  let s := source.reset r t
  let ms := maskDict (t%4) a
  refine (maskDot p r t f source a ms.length (fun l => ms.getD l {})
    (fun l => digit w l x) (fun _ hi => dictLength (Nat.mod_lt t (by decide)) ha hi)).trans ?_
  apply sum_congr rfl
  intro h hh
  have keep := Nat.le_of_lt_succ (mem_range.mp hh)
  apply sum_congr rfl
  intro j hj
  apply congrArg ((↑((s.center-a).choose j) : ℚ) * ·)
  refine openModeSum op p f s a h j ha le keep ?_ pad src
  intro v hv _ old
  have early : t ≠ r.last := by simp [closing] at op; exact op.2
  obtain ⟨mode,_,move⟩ := List.mem_flatMap.mp hv
  have bound := Nat.le_of_lt_succ (mem_range.mp hj)
  by_contra ne
  exact oldRequires early (by dsimp [s] at *; omega) move old

#print axioms openLayer
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
