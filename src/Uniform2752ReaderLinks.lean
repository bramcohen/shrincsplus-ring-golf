import Uniform2752ReaderBalance

/-! Saved ticks for linked terminals. Each action spends its own tick
first. Its extra ticks must be distinct earlier zero-cost steps, and
no two terminals may use the same predecessor. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Outer.Joint.ExtMeter Outer.Joint.ExtMeterB
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame
variable {sz : Sizes} {K : Type}

private theorem prefix_bound (k : ℕ → ℕ) (n : ℕ)
    (spend : ∀ i, Fin (k i) → ℕ)
    (time : ∀ i < n, ∀ t, spend i t ≤ i)
    (unique : ∀ i < n, ∀ j < n, ∀ t u, spend i t = spend j u → i = j ∧ t.val = u.val) :
    (∑ i ∈ range n, k i) ≤ n := by
  let f : (Σ i : Fin n, Fin (k i.val)) → Fin n := fun z =>
    ⟨spend z.1.val z.2, lt_of_le_of_lt (time _ z.1.isLt _) z.1.isLt⟩
  have inj : Function.Injective f := by
    rintro ⟨i,t⟩ ⟨j,u⟩ e
    obtain ⟨eq, et⟩ := unique _ i.isLt _ j.isLt t u (congrArg Fin.val e)
    have h : i = j := Fin.ext eq
    subst j
    rw [Fin.ext et]
  simpa only [Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_eq_sum_range k]
    using Fintype.card_le_of_injective f inj

theorem prefix_of_links (k : ℕ → ℕ) (q : ℕ)
    (link : ∀ i, Fin (k i - 1) → ℕ)
    (saved : ∀ i < q, ∀ t, link i t < i ∧ k (link i t) = 0)
    (once : ∀ i < q, ∀ j < q, ∀ t u, link i t = link j u → i = j ∧ t.val = u.val) :
    ∀ n ≤ q, (∑ i ∈ range n, k i) ≤ n := by
  let pay (i : ℕ) (t : Fin (k i)) :=
    if h : t.val = 0 then i else link i ⟨t.val - 1, by omega⟩
  intro n hn
  refine prefix_bound k n pay ?_ ?_
  · intro i hi t
    unfold pay
    split
    · exact le_rfl
    · exact (saved i (hi.trans_le hn) _).1.le
  intro i hi j hj t u e
  have a := hi.trans_le hn
  have b := hj.trans_le hn
  unfold pay at e
  split at e <;> split at e
  · exact ⟨e, by omega⟩
  · have h := (saved j b ⟨u.val-1, by omega⟩).2
    rw [← e] at h
    omega
  · have h := (saved i a ⟨t.val-1, by omega⟩).2
    rw [e] at h
    omega
  · obtain ⟨eq, et⟩ := once i a j b _ _ e
    exact ⟨eq, by dsimp only at et; omega⟩

end
end Uniform2754.Compiler.Tape.ReaderService
