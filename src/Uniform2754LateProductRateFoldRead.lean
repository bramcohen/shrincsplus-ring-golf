import Uniform2754LateProductRateFoldEq
import Uniform2754LateProductRateBand

/-! Reducing the common longer column recovers each degree-specific matrix. -/
namespace Uniform2754.LateProduct.Fast.Fold
open Short2755.Primary.RootGame.Alias29.Reentry
open Paired Paired.RapidRank Paired.Forest.Single.Prefix
open Alias29 Finset
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1024

private theorem gather_nat (u b e l : ℕ) (v : Bool) (m d : PairLite.Mask) :
    gather u b e l v m d =
      (PairLite.gathered u b (lanes e l) v R B (28-e) m d : ℤ) := by
  rw [gather_eq, gatheredBits]
  have h := sumPower u b (lanes e l) v R B (28-e) (fromBits m) (fromBits d)
  simp only [fromBits, Equiv.apply_symm_apply, ← natLift, ← Nat.cast_pow,
    ← Nat.cast_mul, ← Nat.cast_sum] at h
  exact h.symm

private theorem thin (u b e l : ℕ) (m d : PairLite.Mask) :
    PairLite.gathered u b (lanes e l) true R B (28-e) m d ≤
    PairLite.gathered u b (lanes e l) false R B (28-e) m d := by
  rw [gatheredBits, gatheredBits, poly, poly]
  exact sum_le_sum fun j _ => Nat.mul_le_mul_right _ (thinCode u b j (lanes e l) R _ _)

private theorem quote_nat (u b e l : ℕ) (i a c r o : Bool) (t : ℕ) :
    quote u b e l i a c r o t =
      (Raw.quoted u b (lanes e l) R B (28-e) i a c r o t : ℤ) := by
  simp only [quote, Raw.quoted, gather_nat]
  split_ifs <;> simp only [Nat.cast_zero, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (thin u b e l _ _)]

theorem matrix_poly (u b e l L : ℕ) (i o : Bool) (t : Fin 3) :
    Raw.matrix u b e l R B L i o t.val =
      poly (L+1) B (fun k => Mixed.Kernel.channelEval u b k (lanes e l) i o t R) :=
  Mixed.Kernel.matrixEq u b e l R B L i o t

theorem cut (f : ℕ → ℕ) (n a : ℕ) (h : poly n B f < B^n) :
    poly (n+a) B f % B^n = poly n B f := by
  unfold poly at *
  rw [sum_range_add]
  have dv : B^n ∣ ∑ j ∈ range a, f (n+j) * B^(n+j) :=
    dvd_sum fun j _ => dvd_mul_of_dvd_right (pow_dvd_pow B (by omega)) _
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd dv, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt h]

theorem eval_raw (u b e l : ℕ) (i o : Bool) (t : ℕ) :
    eval u b e l i o t = Raw.matrix u b e l R B (28-e) i o t % B^(28-(e+l)+1) := by
  simp only [eval, quote_nat, ← Nat.cast_add, ← Int.natCast_emod, Int.toNat_natCast]
  rfl

theorem eval_eq {u b e l t : ℕ} {i o : Bool} (hb : b < 8) (h : e+l ≤ 28) (ht : t < 3) :
    eval u b e l i o t = Raw.matrix u b e l R B (28-(e+l)) i o t := by
  let tag : Fin 3 := ⟨t, ht⟩
  rw [eval_raw, matrix_poly u b e l (28-e) i o tag, matrix_poly u b e l (28-(e+l)) i o tag,
    show 28-e+1 = (28-(e+l)+1)+l by omega]
  apply cut
  apply polyBound
  intro k hk
  rw [← Mixed.Kernel.channelPoly]
  have small := channel_bound (u := u) (e := e) (l := l) (k := k) hb (by omega) i o tag
  rw [← Mixed.Kernel.channelPoly] at small
  apply (polyDigits _ R _ small).trans_le
  exact Nat.pow_le_pow_right (by unfold R; positivity) (by
    simp only [populationSize, lanes, if_true, Bool.false_eq_true, if_false]
    omega)

#print axioms eval_eq
end Uniform2754.LateProduct.Fast.Fold
