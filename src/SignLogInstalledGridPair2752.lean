import Uniform2752ReaderGridTop
import Uniform2752PlayerPathReal

/-! The key average and the comparison on one column of the same population.
See docs/reduction/SignLogInstalledMean2752.md. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open ShrincsGolf Finset
open ShrincsGolfCandidate.CodeW (umean)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (key key_lo key_hi key_toNat)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

abbrev Half := Fin (2^128)

def paired : Half × Half ≃ SecretKey where
  toFun j := key j.1 j.2
  invFun k := (⟨k.toNat % 2^128, Nat.mod_lt _ (by decide)⟩,
    ⟨k.toNat / 2^128, by have := k.isLt; omega⟩)
  left_inv j := Prod.ext (Fin.ext (key_lo j.1 j.2)) (Fin.ext (key_hi j.1 j.2))
  right_inv k := by
    apply BitVec.eq_of_toNat_eq
    rw [key_toNat]
    exact Nat.mod_add_div _ _

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

omit [Nonempty Ω] in
private theorem average_equiv {n : ℕ} {Y : Type} [Fintype Y]
    (e : Fin n × Fin n ≃ Y) (v : Y → ℚ) (X : Ω → Fin n → Fin n → ℚ)
    (col : ∀ a b, v (e (a,b)) ≤ univ.expect (fun ω => X ω a b)) :
    umean Y v ≤ (∑ ω, ∑ a, ∑ b, X ω a b) /
      ((Fintype.card Ω : ℚ) * ((n : ℚ) * n)) := by
  have card : Fintype.card Y = n * n := by
    rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
  unfold umean
  rw [← e.sum_comp v, Fintype.sum_prod_type, card, Nat.cast_mul]
  refine le_trans (div_le_div_of_nonneg_right
    (sum_le_sum fun a _ => sum_le_sum fun b _ => col a b) (by positivity)) ?_
  apply le_of_eq
  have flip (a : Fin n) : (∑ b, ∑ ω, X ω a b) = ∑ ω, ∑ b, X ω a b := sum_comm
  simp only [Fintype.expect_eq_sum_div_card, div_eq_mul_inv, ← Finset.sum_mul, flip]
  rw [sum_comm, mul_assoc]
  simp only [mul_inv]

omit [Nonempty Ω] in
theorem pair_average (v : SecretKey → ℚ) (X : PairValues Ω)
    (col : ∀ a b, v (key a b) ≤ univ.expect (fun ω => X ω a b)) :
    umean SecretKey v ≤ gridMean X := by
  have h := average_equiv paired v X col
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

omit [Nonempty Ω] in
/-- Reindex the source copies with their private coins before bounding the path. -/
theorem column {Table Coin : Type} (L : (Table → ℚ) → ℚ)
    (v : Table → ℚ) (source target : Ω → Table) (coin : Ω → Coin)
    (mean : (Coin → ℚ) → ℚ) (W : Table → Coin → ℚ) (X : Ω → ℚ)
    (law : ∀ F : Table → Coin → ℚ,
      univ.expect (fun ω => F (source ω) (coin ω)) = L (fun y => mean (F y)))
    (realize : ∀ y, mean (W y) = v y)
    (exchange : ∃ π : Equiv.Perm Ω, ∀ ω, source (π ω) = target ω ∧ coin (π ω) = coin ω)
    (path : ∀ ω, W (target ω) (coin ω) ≤ X ω) :
    L v ≤ univ.expect X := by
  obtain ⟨π, matchCopy⟩ := exchange
  have src := law W
  rw [show (fun y => mean (W y)) = v from funext realize] at src
  rw [← src, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    ← Equiv.sum_comp π (fun ω => W (source ω) (coin ω))]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro ω _
  rw [(matchCopy ω).1, (matchCopy ω).2]
  exact path ω

#print axioms pair_average
#print axioms column
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
