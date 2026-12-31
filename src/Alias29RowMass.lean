import Alias29RowLink
namespace Short2755.Primary.RootGame.Alias29.Paths
open Contacts Finset _root_.Alias29.CDF _root_.Alias29.Transform
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
variable {H A : Type} [Fintype H] [Fintype A]
variable (d : H → A → Draw) (w : Path) (b : ℕ) (wt : H → A → ℕ)
omit [Fintype H] in
theorem safe (k a c : ℕ) (start boost : ℕ) (hs : start ≤ 4) (hb : boost = 0 ∨ boost = 2)
  (x : Groups k a c) : sumCopies (profiles start boost k a c x) ≤ 128 := by
 rcases x with x|x|x
 · exact le_trans (profileLimits.1 0 (by decide)).le (by decide)
 · have e := profileLimits.2.2 start (by omega) false
   rcases hb with rfl|rfl
   · exact e.2.trans (by decide)
   · exact e.1
 · have e := profileLimits.2.2 start (by omega) true
   rcases hb with rfl|rfl
   · exact e.2.trans (by decide)
   · exact e.1
end Short2755.Primary.RootGame.Alias29.Paths
