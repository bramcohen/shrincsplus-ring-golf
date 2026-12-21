import Uniform2754IncompleteForestEvalEq
import Uniform2754IncompleteForestSmall
import Uniform2754IncompleteForestTwo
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
namespace Stem

open Forest in
theorem allTwo {L gap : ℕ} (lo : 1 ≤ L) (hi : L ≤ 8)
    (hg : gap = 0 ∨ (gap = 1 ∧ 5 ≤ L)) : Forest.TwoChecked L gap := by
    rcases hg with rfl|⟨rfl,hl⟩
    · interval_cases L
      exacts [two_1_0,two_2_0,two_3_0,two_4_0,two_5_0,two_6_0,two_7_0,two_8_0]
    interval_cases L
    exacts [two_5_1,two_6_1,two_7_1,two_8_1]

theorem priceAtTwo {L gap c e : ℕ} (lo : 1 ≤ L) (hi : L ≤ 8)
    (hg : gap = 0 ∨ (gap = 1 ∧ 5 ≤ L)) (hc : c ≤ 28)
    (he : e = 4 ∨ e = 6 ∨ e = 7 ∨ e = 8) (r : ℕ) :
    nodeBill L 2 c r gap e =
      ((((Forest.twoRow L gap).getD c 0) / (2^32)^r % (2^32) : ℕ) : ℚ) := by
  obtain ⟨room,value⟩ := allTwo lo hi hg ⟨c,by omega⟩
  have test := Forest.eval_eq L hi (gap:ℤ)
  have bound : Forest.packed L 2 gap (fun i => i.1) 1 c (-1) 0 true < 2^32 :=
    by rw [test]; exact room
  change _root_.Uniform2754.ForestEval.evalTwo L gap (2^32) c (-1) 0 true = (Forest.twoRow L gap).getD c 0 at value
  rw [secondPrice he _ _ _ _ _ bound,test,value]

#print axioms priceAtTwo
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
