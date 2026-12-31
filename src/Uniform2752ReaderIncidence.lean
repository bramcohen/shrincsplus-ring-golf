import Uniform2752ReaderService

/-! ReaderService §4. A cardinality check on a proposed physical mark
suffices for the guard, independently of the input fee gate. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader (avg)
open Outer.Joint.ExtMeter Outer.Joint.ExtMeterB
open Finset
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option exponentiation.threshold 10000

def physicalCap : Fin 14 → ℚ
  | 1 | 2 | 8 | 9 | 10 => Uniform2754.Menu.m
  | 3 => 2 * Uniform2754.Menu.m
  | 4 => 2 * rateC
  | 5 => 128070 / 2^144
  | 7 => (((2^64 + 134) / 135 : ℕ) : ℚ) / 2^185
  | 12 => 4 * rateC
  | 13 => 5 * floorQ + 6 * floorQ^2
  | _ => 0

theorem cap_le_hit : ∀ j : Fin 14, physicalCap j ≤ (actionTable2752 j).hit := by
  decide +kernel

theorem Bid.hit (b : Bid) : b.rate.hit = (actionTable2752 b.row).hit := by
  unfold rate
  dsimp only
  split <;> rfl

theorem Bid.ticks (b : Bid) : b.rate.k = (actionTable2752 b.row).k := by
  unfold rate
  dsimp only
  split <;> rfl

theorem incidence_count (p : Answer → Prop) :
    incidence p = ENNReal.ofReal (((univ.filter p).card : ℝ) / 2^256) := by
  let w := ENNReal.ofReal (((2^256 : ℚ)⁻¹) : ℝ)
  have e (z : Answer) :
      ENNReal.ofReal (flag (p z) : ℝ) * ENNReal.ofReal (singleDraw.wt z : ℝ) =
        if p z then w else 0 := by
    by_cases h : p z <;> simp [flag, h, singleDraw, w]
  unfold incidence avg
  simp only [e, ← sum_filter, sum_const, nsmul_eq_mul]
  unfold w
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]
  push_cast
  rfl

theorem Bid.guard (b : Bid)
    (count : ((univ.filter b.target).card : ℚ) ≤ 2^256 * physicalCap b.row) :
    (guarded b).mark = b.target := by
  apply mark_of_bound
  rw [incidence_count, b.hit]
  apply ENNReal.ofReal_le_ofReal
  have h : ((univ.filter b.target).card : ℚ) / 2^256 ≤ (actionTable2752 b.row).hit :=
    ((div_le_iff₀ (by positivity : (0 : ℚ) < 2^256)).mpr
      (count.trans_eq (mul_comm _ _))).trans (cap_le_hit b.row)
  simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] using
    (Rat.cast_le (K := ℝ)).mpr h

end
end Uniform2754.Compiler.Tape.ReaderService
