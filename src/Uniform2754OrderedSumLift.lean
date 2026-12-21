import Uniform2754OrderedShapesSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
/-!
UNTESTED (not built by the author).

Piece (35): lifting the single-term domination of `OrderedDominance` to a sum over templates.

`OrderedShortClass.bound_of_short` leaves, on the quote side, a sum over the templates `g` of one date
(`sum_{g in templates ..} roleQuote ..`).  The review price `shapesSum` is a sum over shapes.  If every
template is matched to its own shape (an injection) and its quote is at most that shape's `cellsSum`, the
sum of quotes is at most `shapesSum`:

* `sum_le_sum_of_injOn`: the generic statement, `sum_{a in G} f a <= sum_{s in Sh} g s` from `phi : G -> Sh`
  injective on `G`, `0 <= g` on `Sh` and `f a <= g (phi a)`;
* `sum_le_shapesSum`: the same with `g s = cellsSum (S s) (T s) (Pf s) q (k s) (m s)`, so the sum over `G`
  is at most `shapesSum Sh S T Pf q k m` (nonnegativity of `T`, `Pf` as in `shapesSum_nonneg`).

Consumer: the quote-side inequality of `OrderedShortClass.bound_of_short`.

No `sorry`.
-/
namespace Uniform2754.OrderedAssign
open Finset
open scoped Classical

theorem sum_le_sum_of_injOn {ι σ : Type*} (G : Finset ι) (Sh : Finset σ) (phi : ι → σ)
    (f : ι → ℚ) (g : σ → ℚ) (hphi : ∀ a ∈ G, phi a ∈ Sh)
    (inj : ∀ a ∈ G, ∀ b ∈ G, phi a = phi b → a = b)
    (hg : ∀ s ∈ Sh, 0 ≤ g s) (h : ∀ a ∈ G, f a ≤ g (phi a)) :
    ∑ a ∈ G, f a ≤ ∑ s ∈ Sh, g s := by
  have h1 : ∑ a ∈ G, f a ≤ ∑ a ∈ G, g (phi a) := Finset.sum_le_sum h
  have h2 : ∑ a ∈ G, g (phi a) = ∑ s ∈ G.image phi, g s :=
    (Finset.sum_image (fun a ha b hb e => inj a ha b hb e)).symm
  have h3 : G.image phi ⊆ Sh := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    exact hphi a ha
  have h4 : ∑ s ∈ G.image phi, g s ≤ ∑ s ∈ Sh, g s :=
    Finset.sum_le_sum_of_subset_of_nonneg h3 (fun s hs _ => hg s hs)
  exact h1.trans (h2.trans_le h4)

theorem sum_le_shapesSum {ι σ : Type*} (G : Finset ι) (Sh : Finset σ) (phi : ι → σ)
    (S : σ → Finset (ℕ × ℕ × ℕ × ℕ)) {T : σ → ℕ → ℕ → ℕ → ℕ → ℚ} {Pf : σ → ℕ → ℚ}
    (hT : ∀ s A B C D, 0 ≤ T s A B C D) (hP : ∀ s f, 0 ≤ Pf s f) (q : ℕ) (k m : σ → ℕ)
    (f : ι → ℚ) (hphi : ∀ a ∈ G, phi a ∈ Sh)
    (inj : ∀ a ∈ G, ∀ b ∈ G, phi a = phi b → a = b)
    (h : ∀ a ∈ G, f a ≤ cellsSum (S (phi a)) (T (phi a)) (Pf (phi a)) q (k (phi a)) (m (phi a))) :
    ∑ a ∈ G, f a ≤ shapesSum Sh S T Pf q k m := by
  unfold shapesSum
  exact sum_le_sum_of_injOn G Sh phi f (fun s => cellsSum (S s) (T s) (Pf s) q (k s) (m s)) hphi inj
    (fun s _ => cellsSum_nonneg (S s) (hT s) (hP s) q (k s) (m s)) h

#print axioms sum_le_sum_of_injOn
#print axioms sum_le_shapesSum

end Uniform2754.OrderedAssign
