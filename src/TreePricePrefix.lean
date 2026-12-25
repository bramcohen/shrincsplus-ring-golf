import TreePriceRoot

/-! A local estimate for prefix-weighted signing costs. The caller splits
off a fresh tree sample. Only the fibers carrying nonzero weight need an
invariant prefix and a demand in range. -/

namespace Uniform2752.TreeCost
open Trees Finset BigOperators ShrincsGolfCandidate.Match
open ShortCost (rate)
set_option autoImplicit false

variable {X P : Type} [Fintype X] [Fintype P]

/-- Replacing the tree coordinates while preserving the prefix may
change the demand. The weight must be unchanged on the support, as in
`Access.Prefix`. No normalization by the mass of a prefix is needed. -/
theorem Sample.Upper.weighted {p : Shape} {x : Sample p} {A : ℕ → ℕ}
    (h : x.Upper A) (e : X ≃ P × x.Ω) (W : X → ℝ) (nn : ∀ a, 0 ≤ W a)
    (stable : ∀ a, W a ≠ 0 → ∀ b, (e b).1 = (e a).1 → W b = W a)
    (demand : X → ℕ) (ht : ∀ a, W a ≠ 0 → demand a ≤ p.out) :
    (𝔼 a, W a * rate ^ calls p (demand a) (x.tape (e a).2)) ≤
      (𝔼 a, W a) * rate ^ A p.out := by
  let _ := x.finite
  rw [← ex_equiv e.symm (fun a => W a * rate ^ calls p (demand a) (x.tape (e a).2)),
    ← ex_equiv e.symm W, ex_prod, ex_prod, expect_mul]
  refine ex_le_ex fun hist => ?_
  by_cases nz : ∃ a, W (e.symm (hist, a)) ≠ 0
  · obtain ⟨a, ha⟩ := nz
    have : Nonempty x.Ω := ⟨a⟩
    have same (b : x.Ω) : W (e.symm (hist, b)) = W (e.symm (hist, a)) :=
      stable _ ha _ (by simp)
    have le (b : x.Ω) : demand (e.symm (hist, b)) ≤ p.out :=
      ht _ (by rw [same]; exact ha)
    simp only [Equiv.apply_symm_apply, same, ← mul_expect, Fintype.expect_const]
    exact mul_le_mul_of_nonneg_left (h.adaptive (fun b => demand (e.symm (hist,b))) le) (nn _)
  · push Not at nz
    simp [nz]

namespace HT1

/-- Local prefix estimate for one HT1 traversal, including a demand
selected using the answers. `e` supplies the independent product from
`experiment`. No fresh split is asserted for an actual signing image. -/
theorem weighted_tree_moment (x : Tape short) {N : ℕ} (hN : 2^119 ≤ N)
    (e : X ≃ P × (experiment x N).Ω) (W : X → ℝ) (nn : ∀ a, 0 ≤ W a)
    (stable : ∀ a, W a ≠ 0 → ∀ b, (e b).1 = (e a).1 → W b = W a)
    (demand : X → ℕ) (ht : ∀ a, W a ≠ 0 → demand a ≤ (JoinTails.widths 1).get 0) :
    (𝔼 a, W a * rate ^ calls ht1 (demand a) ((experiment x N).tape (e a).2)) ≤
      (𝔼 a, W a) * rate ^ 81901 := by
  have h : (experiment x N).Upper (fun _ => 81901) := fun _ h => tree_moment x hN h
  exact h.weighted e W nn stable demand ht

#print axioms Sample.Upper.weighted
#print axioms weighted_tree_moment

end HT1
end Uniform2752.TreeCost
