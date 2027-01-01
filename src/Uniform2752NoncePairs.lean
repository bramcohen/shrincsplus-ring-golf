import Uniform2752NonceFirst

/-! Fix the two opposite labels before comparing the differing side. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2000

variable {V I Y B : Type} [Fintype V] [Fintype I] [Fintype B]
    [DecidableEq B] [DecidableEq I] [DecidableEq Y]

def offDiag (u w : I → ℝ) (g : I → Y) : ℝ :=
  ∑ i, ∑ j, if i ≠ j ∧ g i = g j then u i * w j else 0

theorem differentCount (E : V → Prop) (opp : V → B) (x y : V → I)
    (g : B → I → Y) (u w : B → I → ℝ)
    (necessary : ∀ v, E v → x v ≠ y v ∧ g (opp v) (x v) = g (opp v) (y v))
    (independent : ∀ b (f : I → I → ℝ),
      (∑ v ∈ univ.filter (fun v => opp v = b), f (x v) (y v)) =
        ((univ.filter (fun v => opp v = b)).card : ℝ) *
          ∑ i, ∑ j, u b i * w b j * f i j)
    (good : ∀ b, offDiag (u b) (w b) (g b) ≤ fee) :
    ((univ.filter E).card : ℝ) ≤ Fintype.card V * fee := by
  let cost := fun v => if E v then (1:ℝ) else 0
  suffices (∑ v, cost v) ≤ ∑ _v : V, fee by
    simpa [cost, sum_boole] using this
  rw [← sum_fiberwise (s := univ) (g := opp) (f := cost),
      ← sum_fiberwise (s := univ) (g := opp) (f := fun _ => fee)]
  refine sum_le_sum fun b _ => ?_
  let f := fun i j => if i ≠ j ∧ g b i = g b j then (1:ℝ) else 0
  have pw (v : V) (h : v ∈ univ.filter (fun v => opp v = b)) :
      cost v ≤ f (x v) (y v) := by
    by_cases he : E v
    · have e := necessary v he
      rw [(mem_filter.mp h).2] at e
      simp only [cost, f, if_pos he, if_pos e, le_refl]
    · simp only [cost, if_neg he]
      unfold f
      split <;> norm_num
  refine (sum_le_sum pw).trans ?_
  rw [independent b f, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa [offDiag, f, mul_ite] using good b

theorem independentNonce (E : V → Prop) (x y : V → I) (u w : I → ℝ)
    (necessary : ∀ v, E v → x v = y v)
    (independent : ∀ f : I → I → ℝ, (∑ v, f (x v) (y v)) =
      Fintype.card V * ∑ i, ∑ j, u i * w j * f i j)
    (nonneg : ∀ i, 0 ≤ u i) (total : ∑ i, u i = 1)
    (atom : ∀ j, w j ≤ fee) :
    ((univ.filter E).card : ℝ) ≤ Fintype.card V * fee := by
  let f := fun i j : I => if i = j then (1:ℝ) else 0
  have sub : univ.filter E ⊆ univ.filter (fun v => x v = y v) := by
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _, necessary v (mem_filter.mp hv).2⟩
  have eq : ((univ.filter (fun v => x v = y v)).card : ℝ) = ∑ v, f (x v) (y v) := by
    simp [f, sum_boole]
  refine (Nat.cast_le.mpr (card_le_card sub)).trans ?_
  rw [eq, independent f]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (atom i) (nonneg i))
  rw [← sum_mul, total, one_mul] at h
  simpa [f, mul_ite] using h

#print axioms differentCount
#print axioms independentNonce
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
