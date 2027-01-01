import RetainMerged2752
import Uniform2754RimArithmeticDefPack

/-! SourceLean2752.md, Pooling before regular column expansion. -/
namespace RetainPacked2752.Pool
open RetainBatch2752
open Polynomial
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
  (packed_digit)
set_option autoImplicit false
set_option maxHeartbeats 1500000

def readBlock (u b q : ℕ) (xs : Batch Output) (R : ℕ) :=
  value (fun x => blockMass x.2 u b q R (R^(q+1))) xs

def pooled (u b q : ℕ) (xs : Batch Output) : Vec :=
  let U := 1 + readBlock u b q xs 1
  let A := readBlock u b q xs U
  fun r => A / U^r % U

noncomputable section

def paints (t n : ℕ) (f : ℕ → Polynomial ℕ) :=
  f 1 ^ (n - min t n) *
    (f 2 ^ (min t n - (if t=2 then 1 else 0)) * f 4 ^ (if t=2 then 1 else 0))

def block (w : State) (u b q : ℕ) : Polynomial ℕ :=
  let part := fun a t => 1 + C (enter a 0 t * (den u b/4096)) * X +
    C (enter a 2 t * (den u b/4096)) * X^(q+1)
  let extra := 1 + C (num u b) * X + C (num u b) * X^(q+1)
  paints (eraseThree w.ty) w.y (fun c => part 2 (trim w 2 c)) *
    paints (eraseThree w.tz) w.z (fun c => part 3 (trim w 3 c)) *
    extra^(q-w.k-w.x-w.y-w.z)

theorem block_eval (w : State) (u b q R : ℕ) :
    (block w u b q).eval R = blockMass w u b q R (R^(q+1)) := by
  simp only [block, paints, blockMass, palette, eval_mul, eval_add, eval_pow,
    eval_C, eval_X, eval_one, one_pow, one_mul]

theorem block_coeff (w : State) (u b q r : ℕ) :
    (block w u b q).coeff r = incoming u b q w r := by
  have h := packed_digit r (1 + (block w u b q).eval 1) (block w u b q)
    (by omega)
  simp only [block_eval, one_pow] at h
  exact h.symm

def total (u b q : ℕ) : Batch Output → Polynomial ℕ
  | [] => 0
  | (x,m)::xs => C m * block x.2 u b q + total u b q xs

theorem total_eval (u b q R : ℕ) (xs : Batch Output) :
    (total u b q xs).eval R = readBlock u b q xs R := by
  unfold readBlock
  induction xs with
  | nil => simp [total, value]
  | cons x xs ih =>
    rcases x with ⟨x,m⟩
    rw [total, eval_add, eval_mul, eval_C, block_eval, ih, value]

theorem pooled_eq (u b q : ℕ) (xs : Batch Output) (r : ℕ) :
    pooled u b q xs r = value (fun x => incoming u b q x.2 r) xs := by
  have h := packed_digit r (1 + (total u b q xs).eval 1) (total u b q xs)
    (by omega)
  simp only [total_eval] at h
  refine h.trans ?_
  clear h
  induction xs with
  | nil => simp [total, value]
  | cons x xs ih =>
    rcases x with ⟨x,m⟩
    rw [total, coeff_add, coeff_C_mul, block_coeff, ih, value]

#print axioms block_eval
#print axioms block_coeff
#print axioms total_eval
#print axioms pooled_eq
end
end RetainPacked2752.Pool
