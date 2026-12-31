import Uniform2752CoupledExchange

/-! The full assignment after adaptive exchange, conditional on exterior data.
Summing over tape and free words preserves every statistic of the destination. -/
namespace Alias29.U2752.Coupled
open scoped Classical
open Finset
noncomputable section
set_option autoImplicit false
variable {Q A : Type} {N : Finset Q} {n : ℕ} (S : Adaptive (A := A) N n)

def fillFree (outside : Q → A) (w : Cells N → A) (q : Q) : A :=
  if h : q ∈ N then w ⟨q, h⟩ else outside q

theorem exchange_fill (outside : Q → A) (w : Cells N → A) (d : Fin n → A) :
    destFull S (fillFree outside w) d = fillFree outside (dest S w d) := by
  funext q
  by_cases h : q ∈ N
  · have e := destFull_restrict S (fillFree outside w) d ⟨q, h⟩
    have same : (fun c : Cells N => fillFree outside w c.1) = w := by
      funext c
      simp only [fillFree, dif_pos c.2]
    rw [same] at e
    rw [show fillFree outside (dest S w d) q = dest S w d ⟨q,h⟩ by
      unfold fillFree
      rw [dif_pos h]]
    exact e
  · rw [dest_same S _ _ (fun j e => h (S.inN d j q e))]
    simp only [fillFree, dif_neg h]

theorem exchange_sum [Fintype A] {M : Type} [AddCommMonoid M]
    (outside : Q → A) (G : (Q → A) → M) :
    (∑ w : Cells N → A, ∑ d : Fin n → A, G (destFull S (fillFree outside w) d)) =
      ∑ w : Cells N → A, ∑ _d : Fin n → A, G (fillFree outside w) := by
  have e := sum_transfer S (fun z => G (fillFree outside z.1))
  simp only [Fintype.sum_prod_type, exchange] at e
  simp only [exchange_fill]
  exact e

/-- The exterior can contain the secret, selector, all opening data and
private player coins. Only the two inner sums require uniform weights. -/
theorem exchange_mixture [Fintype A] {I : Type} [Fintype I] {M : Type} [Semiring M]
    (free : I → Finset Q) (schedule : ∀ i, Adaptive (A := A) (free i) n)
    (outside : I → Q → A) (mass : I → M) (G : I → (Q → A) → M) :
    (∑ i, mass i * ∑ w : Cells (free i) → A, ∑ d : Fin n → A,
      G i (destFull (schedule i) (fillFree (outside i) w) d)) =
    ∑ i, mass i * ∑ w : Cells (free i) → A, ∑ _d : Fin n → A,
      G i (fillFree (outside i) w) := by
  refine sum_congr rfl fun i _ => ?_
  rw [exchange_sum]

end
end Alias29.U2752.Coupled
-- probe 1231b
