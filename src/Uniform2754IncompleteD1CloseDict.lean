import Uniform2754IncompleteD1CloseLayer
import Uniform2754IncompleteD1DictCap
import Uniform2754IncompleteD1PriceLimit

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit)
set_option Elab.async false

theorem closeDict {r : Row} {t : ℕ} (cl : closing r t = true)
    (f : State → ℚ) (source : State) (a : ℕ)
    (ha : a ≤ activeLimit (t%4)) (le : a ≤ (source.reset r t).center)
    {w x b : ℕ} (pad : b+65 ≤ w)
    (src : _root_.Uniform2754.SideEval.Wide.guard w (maskDict (t%4) a).length b x = true) :
    let s := source.reset r t
    let ms := maskDict (t%4) a
    (∑ l ∈ range ms.length, (digit w l x : ℚ) * step rankPrice r t f (masked source (ms.getD l {}))) =
      binomial s.center (closeResult r t f s (fun l => ms.getD l {}) ms.length w x) := by
  have hp := Nat.mod_lt t (by decide : 0 < 4)
  obtain ⟨pos,cap⟩ := dictCap hp ha
  refine closeLayer cl f source (fun l => (maskDict (t%4) a).getD l {})
    (by omega) (by omega) src pos (rateCapacity cap pad) ?_ ?_
  · intro i hi
    exact (dictLength hp ha hi).le.trans le
  · intro s j _ v _ i _
    rw [moveRateEq]
    exact priceLimit _ _ _

#print axioms closeDict
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
