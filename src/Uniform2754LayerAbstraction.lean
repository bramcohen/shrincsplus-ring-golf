import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
/-!
UNTESTED (not built by the author).

The abstraction lemma of the coarse supersolution certificate for a weighted layer recursion.

A layer is a mass `m : σ → ℕ` on a finite set `S` of states, the next layer is `s' ↦ ∑ s ∈ S, m s * w s s'`.
A coarsening `c : σ → γ` of the states and a coarse table `V : γ → ℕ` bound a layer if the mass over every fibre of
`c` is at most `V` of its class.  If the transition weights respect the coarsening (`hW`: the weight landing in a
fibre of `c` from any state of the class `g` is at most the coarse weight `W g g'`) and `V'` dominates the coarse
step (`∑ g, V g * W g g' ≤ V' g'`), then `V'` bounds the next layer on the fibres.

* `push_bound`: one step of the recursion;
* `final_bound`: a final-class mass `∑ s ∈ S with comp s, m s` is at most the sum of `V g` over the coarse classes
  `g` that the predicate `comp` allows, provided `comp` depends only on the class (`comp s → cc (c s)`).

The data of a certificate is the coarsening, the tables `V`, `W` and the finite checks `hW`, `hV'`; no state of the
fine recursion has to be enumerated by the checks of the coarse recursion.  No `sorry`.
-/
namespace Uniform2754.LayerAbstraction
open Finset
open scoped Classical

theorem push_bound {σ γ : Type} (c : σ → γ) (S S' : Finset σ) (G : Finset γ)
    (hc : ∀ s ∈ S, c s ∈ G) (w : σ → σ → ℕ) (W : γ → γ → ℕ)
    (hW : ∀ s ∈ S, ∀ g', ∑ s' ∈ S'.filter (fun t => c t = g'), w s s' ≤ W (c s) g')
    (m : σ → ℕ) (V : γ → ℕ)
    (hm : ∀ g ∈ G, ∑ s ∈ S.filter (fun t => c t = g), m s ≤ V g)
    (g' : γ) (V' : ℕ) (hV' : ∑ g ∈ G, V g * W g g' ≤ V') :
    ∑ s' ∈ S'.filter (fun t => c t = g'), ∑ s ∈ S, m s * w s s' ≤ V' := by
  calc ∑ s' ∈ S'.filter (fun t => c t = g'), ∑ s ∈ S, m s * w s s'
      = ∑ s ∈ S, ∑ s' ∈ S'.filter (fun t => c t = g'), m s * w s s' := sum_comm
    _ = ∑ s ∈ S, m s * ∑ s' ∈ S'.filter (fun t => c t = g'), w s s' := by
        refine sum_congr rfl fun s _ => ?_
        rw [mul_sum]
    _ ≤ ∑ s ∈ S, m s * W (c s) g' :=
        sum_le_sum fun s hs => Nat.mul_le_mul_left _ (hW s hs g')
    _ = ∑ g ∈ G, ∑ s ∈ S.filter (fun t => c t = g), m s * W (c s) g' :=
        (sum_fiberwise_of_maps_to (s := S) (t := G) (g := c) hc (fun s => m s * W (c s) g')).symm
    _ = ∑ g ∈ G, (∑ s ∈ S.filter (fun t => c t = g), m s) * W g g' := by
        refine sum_congr rfl fun g _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun s hs => ?_
        rw [(mem_filter.mp hs).2]
    _ ≤ ∑ g ∈ G, V g * W g g' := sum_le_sum fun g hg => Nat.mul_le_mul_right _ (hm g hg)
    _ ≤ V' := hV'

theorem final_bound {σ γ : Type} (c : σ → γ) (S : Finset σ) (G : Finset γ)
    (hc : ∀ s ∈ S, c s ∈ G) (comp : σ → Prop) (cc : γ → Prop)
    (hcomp : ∀ s ∈ S, comp s → cc (c s))
    (m : σ → ℕ) (V : γ → ℕ)
    (hm : ∀ g ∈ G, ∑ s ∈ S.filter (fun t => c t = g), m s ≤ V g) :
    ∑ s ∈ S.filter comp, m s ≤ ∑ g ∈ G.filter cc, V g := by
  calc ∑ s ∈ S.filter comp, m s
      ≤ ∑ s ∈ S.filter (fun t => cc (c t)), m s := by
        refine sum_le_sum_of_subset ?_
        intro s hs
        rw [mem_filter] at hs ⊢
        exact ⟨hs.1, hcomp s hs.1 hs.2⟩
    _ = ∑ g ∈ G.filter cc, ∑ s ∈ S.filter (fun t => c t = g), m s := by
        rw [← sum_fiberwise_of_maps_to (s := S.filter (fun t => cc (c t))) (t := G.filter cc) (g := c)
          (fun s hs => by
            rw [mem_filter] at hs ⊢
            exact ⟨hc s hs.1, hs.2⟩) m]
        refine sum_congr rfl fun g hg => ?_
        refine sum_congr ?_ fun _ _ => rfl
        ext s
        simp only [mem_filter]
        constructor
        · rintro ⟨⟨hs, _⟩, e⟩
          exact ⟨hs, e⟩
        · rintro ⟨hs, e⟩
          exact ⟨⟨hs, by rw [e]; exact (mem_filter.mp hg).2⟩, e⟩
    _ ≤ ∑ g ∈ G.filter cc, V g :=
        sum_le_sum fun g hg => hm g (mem_filter.mp hg).1

#print axioms push_bound
#print axioms final_bound

end Uniform2754.LayerAbstraction
