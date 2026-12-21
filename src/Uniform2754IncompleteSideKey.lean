import Uniform2754IncompleteSideTotals
import Uniform2754IncompleteSideKeyScale

namespace Uniform2754.SideEval.Key

noncomputable def primary {m L h c : ℕ} (a : Key m L h c) : Uniform2754.IncompleteRows.Primary :=
  ⟨a.rate, a.rate_pos, a.scalar, fun _ => 0⟩

end Uniform2754.SideEval.Key

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
namespace Stem.Layout.Backward
open _root_.Uniform2754.SideEval

theorem keyChoice {m L h c : ℕ} (a : Key m L h c) (q : ℕ) :
    StartChoice m q L h c a.primary :=
  generatedChoice m q L h c a.price (2^a.bits) a.primary
    a.length a.positive (Nat.pow_pos (by decide)) a.width_le a.rate_eq a.scalar_le

#print axioms keyChoice
end Stem.Layout.Backward
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
