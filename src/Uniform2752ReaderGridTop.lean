import Uniform2752ReaderTop
import Uniform2752PlayerPathPay

/-! Normalize the player-path sum on the paired-key population.
The unusable count appears once and the suffix amount excludes the four
initial fees. No sign assumption on the path summands is needed. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows Finset
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

private theorem normalize_path {m b x t e l r n : ℚ}
    (hm : 0 < m) (hn : 0 < n) (hb : b = e * m)
    (h : x ≤ b*n + t + (m*n)*l + (m*n)*r) :
    x / (m*n) ≤ e + t / (m*n) + (l+r) := by
  have hp := mul_pos hm hn
  apply (div_le_iff₀ hp).mpr
  rw [add_mul, add_mul, div_mul_cancel₀ _ hp.ne']
  exact h.trans_eq (by rw [hb]; ring)

theorem castQ_subadd (a b : ℚ) : castQ (a+b) ≤ castQ a + castQ b := by
  unfold castQ
  rw [Rat.cast_add]
  exact ENNReal.ofReal_add_le

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]
abbrev PairValues (Ω : Type) := Ω → Fin (2^128) → Fin (2^128) → ℚ

def gridMean (x : PairValues Ω) :=
  (∑ ω, ∑ a, ∑ s, x ω a s) / ((Fintype.card Ω : ℚ) * (2^128 * 2^128))

theorem grid_normalize (Us : Ω → Prop) (N : ℕ) (X T : PairValues Ω)
    (η : Ω → Fin (2^128) → Fin (2^128) → Prop) (ε : ℚ)
    (hε : (Fintype.card {ω // ¬ Us ω} : ℚ) = ε * Fintype.card Ω)
    (path : (∑ ω, ∑ a, ∑ s, X ω a s) ≤
      (Fintype.card {ω // ¬ Us ω} : ℚ) * (2^128 * 2^128) +
        (∑ ω, ∑ a, ∑ s, (T ω a s + ind (η ω a s))) +
        ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) *
          (1/2^1500 + 3115008 * 2^40 * floorQ * ε) +
        ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) * (6 * N * floorQ^2)) :
    castQ (gridMean X) ≤ castQ ε +
      castQ (gridMean (fun ω a s => T ω a s + ind (η ω a s))) + castQ (debit N ε) := by
  have hm : (0:ℚ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hn : (0:ℚ) < 2^128 * 2^128 := by positivity
  have h := normalize_path hm hn hε path
  exact (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr h)).trans
    ((castQ_subadd _ _).trans (add_le_add (castQ_subadd _ _) le_rfl))

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
