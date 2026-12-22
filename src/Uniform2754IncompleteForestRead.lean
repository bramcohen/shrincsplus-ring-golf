import Uniform2754IncompleteForestExtract
import Uniform2754IncompleteForestWeights
import Uniform2754IncompleteForestMark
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

open _root_.Uniform2754.GridCalc (forestPrice weight_eq)
open Forest

theorem replayCongr (g : ℤ) (h : ℕ) (gap : ℤ) (x y : Spot → ℚ)
    (eq : ∀ i ∈ slotsHere g h, x i = y i)
    (c : ℕ) (l a : ℤ) (need : Bool) (r : ℕ) :
    Forest.replay g h gap x c l a need r = Forest.replay g h gap y c l a need r := by
  induction c generalizing l a need r with
  | zero => rfl
  | succ c ih =>
    rw [Forest.replay,Forest.replay]
    apply sum_congr rfl
    intro i hi
    rw [eq i (mem_filter.mp hi).1]
    cases r <;> simp only [Forest.liftMark,ih]

def forestWord (L b c : ℕ) (gap : ℤ) (e x : ℕ) :=
  Forest.packed L b gap (fun i => _root_.Uniform2754.GridCalc.weight e i.1) x c (-1) 0 true

theorem readNode {b e : ℕ} (hb : b ≤ 10) (he : e = 4 ∨ e = 6 ∨ e = 7 ∨ e = 8)
    (L c : ℕ) (gap : ℤ) (x : ℕ) (room : forestWord L b c gap e 1 < x) (r : ℕ) :
    nodeBill L b c r gap e = ((forestWord L b c gap e x / x^r % x : ℕ) : ℚ) / (2^64)^r := by
  unfold nodeBill forestWord
  rw [←Forest.extractPacked _ _ _ _ _ (by positivity) _ _ _ _ _ room]
  apply replayCongr
  intro i hi
  exact weight_eq he (lt_of_lt_of_le ((slotsMem i).mp hi).1 hb)

#print axioms readNode
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
