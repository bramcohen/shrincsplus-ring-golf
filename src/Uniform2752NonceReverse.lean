import Uniform2752NonceRowBound

/-! Reverse preimage exposure on the destination population. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000

open Real
abbrev MapRow := Alphabet → Word

def pull (s : Finset Alphabet) (r : MapRow) := univ.filter fun i => project (r i) ∈ s

theorem pullMoment (s : Finset Alphabet) (t : ℝ) (ht : 0 ≤ t) :
    (∑ r : MapRow, exp (t * (pull s r).card)) ≤
      ∑ _r : MapRow, exp ((1+1/2^56)*(exp t-1) * s.card) := by
  rw [sum_const,nsmul_eq_mul,card_univ]
  refine (rowMoment (I := Alphabet) (fun a => project a ∈ s) t
    (s.card * atom) ht (wordMass s)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply exp_le_exp.mpr
  have he : 0 ≤ exp t - 1 := by linarith [Real.add_one_le_exp t]
  calc
    _ = (Fintype.card Alphabet * atom) * (exp t - 1) * s.card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right atomBounds.2 he) (Nat.cast_nonneg _)

variable {Z T : Type} [Fintype Z] [Fintype T] [DecidableEq T]

theorem pullStep (proj : Z → T) (read : Z → MapRow) (flat : Flat proj read)
    (s : Z → Finset Alphabet) (fixed : ∀ x y, proj x = proj y → s x = s y)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ z, exp (t * (pull (s z) (read z)).card)) ≤
      ∑ z, exp ((1+1/2^56)*(exp t-1) * (s z).card) := by
  apply onFibres proj read flat
  intro y
  refine ⟨fun r => exp (t * (pull (s y) r).card),
    fun _ => exp ((1+1/2^56)*(exp t-1) * (s y).card),?_,pullMoment _ t ht⟩
  intro z eq
  rw [fixed z y eq]
  exact ⟨le_rfl,le_rfl⟩

structure Backward (Z T : Type) [Fintype Z] [DecidableEq T] (k : ℕ) where
  proj : ℕ → Z → T
  read : ℕ → Z → MapRow
  flat : ∀ i < k, Flat (proj i) (read i)
  apart : ∀ i < k, ∀ j < i, ∀ x y, proj i x = proj i y → read j x = read j y

namespace Backward
variable {k : ℕ} (b : Backward Z T k) (y : Alphabet)

def pre : ℕ → Z → Finset Alphabet
  | 0,_ => {y}
  | i+1,z => pull (pre i z) (b.read i z)

theorem stable (i : ℕ) (hi : i < k) (x z : Z) (eq : b.proj i x = b.proj i z) :
    ∀ j ≤ i, b.pre y j x = b.pre y j z := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro h
    rw [pre,pre,ih (by omega),b.apart i hi j (by omega) x z eq]

def heavy (z : Z) := 2^20 < (b.pre y k z).card

theorem tail (hk : k ≤ 15) :
    ((univ.filter (b.heavy y)).card : ℝ) ≤ (Fintype.card Z : ℝ) / 2^4095 := by
  apply preimageTail (fun i z => (b.pre y i z).card) k hk
  · intro z; simp [pre]
  · intro i hi t ht _
    exact pullStep (b.proj i) (b.read i) (b.flat i hi) (b.pre y i)
      (fun x z eq => b.stable y i hi x z eq i le_rfl) t ht

#print axioms stable
#print axioms tail
end Backward
#print axioms pullMoment
#print axioms pullStep
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
