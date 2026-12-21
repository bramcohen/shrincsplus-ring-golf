import Uniform2754IncompleteForestFirst
import Uniform2754IncompleteForestRead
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

open _root_.Uniform2754.GridCalc (weight_eq forestPrice)

theorem firstPrice {L e : ℕ} (pos : 0 < L) (he : e = 4 ∨ e = 6 ∨ e = 7 ∨ e = 8)
    (c r : ℕ) :
    nodeBill L 1 c r 0 e = if c = L+1 ∧ r = 0 then 1 else 0 := by
  unfold nodeBill
  apply Forest.firstKey L pos
  intro i
  change (forestPrice 8 e 0 : ℚ) = 0
  rw [weight_eq he (by decide : 0 < 10)]
  simp [_root_.Uniform2754.GridCalc.weight]

theorem secondRate {e : ℕ} (he : e = 4 ∨ e = 6 ∨ e = 7 ∨ e = 8)
    (i : ℕ) (hi : i < 2) : (forestPrice 8 e i : ℚ) = (i : ℚ) / 1 := by
  rw [weight_eq he (by omega)]
  interval_cases i <;> norm_num [_root_.Uniform2754.GridCalc.weight]

theorem secondPrice {e : ℕ} (he : e = 4 ∨ e = 6 ∨ e = 7 ∨ e = 8)
    (L c r x : ℕ) (gap : ℤ)
    (room : Forest.packed L 2 gap (fun i => i.1) 1 c (-1) 0 true < x) :
    nodeBill L 2 c r gap e =
      ((Forest.packed L 2 gap (fun i => i.1) x c (-1) 0 true / x^r % x : ℕ) : ℚ) := by
  have eq := Forest.extractPacked _ _ _ _ 1 (by decide) _ _ _ _ _ room r
  rw [one_pow,div_one] at eq
  rw [nodeBill,←eq]
  apply replayCongr
  intro i hi
  exact secondRate he i.1 ((slotsMem i).mp hi).1

#print axioms firstPrice
#print axioms secondPrice
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
