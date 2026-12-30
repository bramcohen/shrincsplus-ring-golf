import RetainMaskWeightProof2752
import Uniform2754RimArithmeticDefPack

/-! SourceLean2752.md, One natural-radix digit for both rank codes. -/
namespace RetainPacked2752.MaskSum
open Polynomial Finset
open Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Duty.Numeric (directCode_bits)
open RapidRank (freeAtEq)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
  (packed_digit)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000

def code (u k E L l m : ℕ) (v : Bool) (R : ℕ) :=
  let n := fun z : Bool => if z then L else E
  if E+L ≤ 5 then directCode u 7 k n v R (bits l) (bits m)
  else Alias29.PairLite.freeAt u 7 k n v R (bits l)

def one (u k E L l m s : ℕ) :=
  digitAt (fun R => code u k E L l m true R + code u k E L l m false R) s

noncomputable section
def poly {I : Type} [Fintype I] (w e : I → ℕ) : Polynomial ℕ :=
  ∑ i, C (w i) * X^(e i)

theorem eval_poly {I : Type} [Fintype I] (w e : I → ℕ) (R : ℕ) :
    (poly w e).eval R = Alias29.Radix.pack R w e := by
  simp only [poly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Alias29.Radix.pack]

theorem code_poly (u k E L l m : ℕ) (v : Bool) :
    ∃ P : Polynomial ℕ, ∀ R, P.eval R = code u k E L l m v R := by
  let n := fun z : Bool => if z then L else E
  let M := fromBits (bits l)
  let f := fun d => poly (whole u 7 k n M v d) (indexOf u 7 k n M)
  have h (d) (R : ℕ) : (f d).eval R = natCode u 7 k n M v d R := by
    rw [packedWhole]
    exact eval_poly _ _ _
  by_cases e : E+L ≤ 5
  · refine ⟨f (fromBits (bits m)), fun R => ?_⟩
    simp only [code, if_pos e, directCode_bits]
    exact h _ _
  · refine ⟨∑ d, f d, fun R => ?_⟩
    simp only [eval_finsetSum, h, natTotal, code, if_neg e]
    simpa only [M, fromBits, Equiv.apply_symm_apply] using
      (freeAtEq u 7 k n v R M).symm

theorem digit_eval (f : ℕ → ℕ) (P : Polynomial ℕ) (h : ∀ R, P.eval R = f R) (s : ℕ) :
    digitAt f s = P.coeff s := by
  have e := packed_digit s _ P (Nat.lt_succ_self (P.eval 1))
  simp only [h] at e
  exact e

theorem code_digit (u k E L l m : ℕ) (v : Bool) (s : ℕ) :
    digitAt (code u k E L l m v) s = maskDigit u k E L l m v s := by
  by_cases e : E+L ≤ 5 <;> simp [digitAt, code, maskDigit, e]

theorem one_eq (u k E L l m s : ℕ) :
    one u k E L l m s = maskDigit u k E L l m true s + maskDigit u k E L l m false s := by
  obtain ⟨P,hp⟩ := code_poly u k E L l m true
  obtain ⟨Q,hq⟩ := code_poly u k E L l m false
  rw [one, digit_eval _ (P+Q) (fun R => by rw [eval_add, hp, hq]), coeff_add,
    ← digit_eval _ P hp, ← digit_eval _ Q hq, code_digit, code_digit]

#print axioms eval_poly
#print axioms code_poly
#print axioms digit_eval
#print axioms code_digit
#print axioms one_eq
end
end RetainPacked2752.MaskSum
