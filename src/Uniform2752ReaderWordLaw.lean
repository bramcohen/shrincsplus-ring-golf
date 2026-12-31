import Uniform2752ReaderStepLaw

/-! Four tests on a uniform word. The tested input at the guard is a
128-bit projection. The input just below the guard uses modulus 135. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Account
open Finset Uniform2754.Menu Outer.Joint.ExtMeter
open Short2755.Windows (floorQ)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 10000

inductive WordTest where
  | ordinary (y : ℕ)
  | below (y : ℕ)
  | guard (y : ℕ)
  | interior (y : ℕ)

namespace WordTest

def price : WordTest → ℚ
  | .ordinary _ => m
  | .below _ => rateV
  | .guard _ => floorQ
  | .interior _ => rateC

def matchesAt : WordTest → Answer → Prop
  | .ordinary y | .interior y => fun w => projection 121 131 w = y
  | .below y => fun w => projection 121 135 w = y
  | .guard y => fun w => w.val % 2^128 = y

private theorem low_bits (y : ℕ) :
    ((univ.filter (matchesAt (.guard y))).card : ℚ) ≤ 2^256 * floorQ := by
  let f : Answer → Fin (2^128) := fun w =>
    ⟨w.val / 2^128, by have := w.isLt; omega⟩
  have h := card_le_card_of_injOn (s := univ.filter (matchesAt (.guard y))) (t := univ)
    f (fun _ _ => mem_univ _) (by
      intro w hw v hv e
      have a : w.val % 2^128 = y := (mem_filter.mp hw).2
      have b : v.val % 2^128 = y := (mem_filter.mp hv).2
      have c : w.val / 2^128 = v.val / 2^128 := congrArg Fin.val e
      apply Fin.ext
      omega)
  rw [card_univ, Fintype.card_fin] at h
  exact (Nat.cast_le.mpr h).trans (by decide +kernel)

theorem bound (t : WordTest) :
    ((univ.filter t.matchesAt).card : ℚ) ≤ 2^256 * t.price := by
  cases t with
  | ordinary y => exact ordinary_fits y
  | below y => exact (show ((_ : Finset Answer).card : ℚ) ≤ 2^256 * physicalCap 7 from
      guardWord_fits y).trans (by change (2:ℚ)^256 * physicalCap 7 ≤ 2^256 * rateV; decide +kernel)
  | guard y => exact low_bits y
  | interior y => exact (show ((_ : Finset Answer).card : ℚ) ≤ 2^256 * physicalCap 2 from
      ordinary_fits y).trans (by change (2:ℚ)^256 * physicalCap 2 ≤ 2^256 * rateC; decide +kernel)

end WordTest

variable {W : Type}

def UniformOn {V : Type} [Fintype V] [DecidableEq V] (s : Finset W) (obs : W → V) :=
  ∀ v, ((s.filter (fun w => obs w = v)).card : ℚ) ≤ s.card * (1 / Fintype.card V)

theorem word_count (s : Finset W) (event : W → Prop) (t : WordTest)
    (obs : W → Answer) (law : UniformOn s obs)
    (cover : ∀ w ∈ s, event w → t.matchesAt (obs w)) :
    ((s.filter event).card : ℚ) ≤ s.card * t.price := by
  refine law_count s event obs univ (fun _ => 1 / (Fintype.card Answer : ℚ))
    t.matchesAt t.price (fun _ _ => mem_univ _) (fun v _ => law v) cover ?_
  rw [← mul_sum, sum_boole, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, one_div,
    inv_mul_le_iff₀ (by positivity)]
  exact t.bound

end
end Uniform2754.Compiler.Tape.ReaderService.Account
