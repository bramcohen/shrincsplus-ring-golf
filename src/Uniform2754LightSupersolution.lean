import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
/-!
UNTESTED (not built by the author).

Pointwise supersolutions of a weighted layer recursion.  A layer recursion is a family of finite state sets
`S n`, weights `w n s s'` and the masses `layer n` with `layer 0 = m0` and
`layer (n+1) s' = ∑ s ∈ S n, layer n s * w n s s'`.

A table `V n : σ → ℕ` (for instance a low-dimensional product form, scaled to naturals) is a supersolution when
`∑ s ∈ S n, V n s * w n s s' ≤ V (n+1) s'` for every destination `s'` of the next layer (the transposed step
`T V ≤ V`, checked state by state or from a closed-form block-transition bound).  Then every layer is below its table
and so is every total.

* `push_pointwise`: one step;
* `layer_le`: the whole recursion from the bound on the first layer;
* `total_le`: the total of a layer is at most the total of its table.

Unlike `LayerAbstraction.push_bound` no coarsening map is needed: the coarse tables are the special case where `V`
is constant on the fibres of a coarsening.  No `sorry`.
-/
namespace Uniform2754.LightSuper
open Finset

theorem push_pointwise {σ : Type} (S : Finset σ) (w : σ → σ → ℕ) (m V : σ → ℕ)
    (hm : ∀ s ∈ S, m s ≤ V s) (s' : σ) (V' : ℕ) (hV : ∑ s ∈ S, V s * w s s' ≤ V') :
    ∑ s ∈ S, m s * w s s' ≤ V' :=
  (sum_le_sum fun s hs => Nat.mul_le_mul_right _ (hm s hs)).trans hV

/-- The masses of the layer recursion. -/
def layer {σ : Type} (S : ℕ → Finset σ) (w : ℕ → σ → σ → ℕ) (m0 : σ → ℕ) : ℕ → σ → ℕ
  | 0 => m0
  | n + 1 => fun s' => ∑ s ∈ S n, layer S w m0 n s * w n s s'

theorem layer_le {σ : Type} (S : ℕ → Finset σ) (w : ℕ → σ → σ → ℕ) (m0 : σ → ℕ) (V : ℕ → σ → ℕ)
    (h0 : ∀ s ∈ S 0, m0 s ≤ V 0 s)
    (hstep : ∀ n, ∀ s' ∈ S (n + 1), ∑ s ∈ S n, V n s * w n s s' ≤ V (n + 1) s') :
    ∀ n, ∀ s ∈ S n, layer S w m0 n s ≤ V n s := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro s' hs'
    exact push_pointwise (S n) (w n) (layer S w m0 n) (V n) ih s' (V (n + 1) s') (hstep n s' hs')

theorem total_le {σ : Type} (S : ℕ → Finset σ) (w : ℕ → σ → σ → ℕ) (m0 : σ → ℕ) (V : ℕ → σ → ℕ)
    (h0 : ∀ s ∈ S 0, m0 s ≤ V 0 s)
    (hstep : ∀ n, ∀ s' ∈ S (n + 1), ∑ s ∈ S n, V n s * w n s s' ≤ V (n + 1) s') (n : ℕ) :
    ∑ s ∈ S n, layer S w m0 n s ≤ ∑ s ∈ S n, V n s :=
  sum_le_sum fun s hs => layer_le S w m0 V h0 hstep n s hs

#print axioms push_pointwise
#print axioms layer_le
#print axioms total_le
end Uniform2754.LightSuper
