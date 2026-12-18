import Uniform2754TransportClassBound
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550

theorem weighted_class {I D : Type} [DecidableEq I] (ix : Finset D)
    (all : Finset I) (piece : D → Finset I) (s : Finset I)
    (cover : all = ix.biUnion piece)
    (dis : ∀ x y, x ≠ y → Disjoint (piece x) (piece y))
    (nonempty : (all ∩ s).Nonempty)
    (p : D → ℚ) (law : ∀ x ∈ ix, ((piece x ∩ s).card : ℚ) / (all ∩ s).card = p x)
    (f : I → ℚ) (g : D → ℚ) (cap : ℚ)
    (upper : ∀ x ∈ ix, ∀ i ∈ piece x ∩ s, f i ≤ g x)
    (price : (∑ x ∈ ix, p x * g x) ≤ cap) :
    (∑ i ∈ all ∩ s, f i) ≤ cap * (all ∩ s).card := by
  have split : all ∩ s = ix.biUnion (fun x => piece x ∩ s) := by
    rw [cover]
    ext i
    simp only [mem_inter,mem_biUnion]
    grind
  have dj : Set.PairwiseDisjoint (↑ix : Set D) (fun x => piece x ∩ s) :=
    fun x _ y _ h => (dis x y h).mono inter_subset_left inter_subset_left
  have pos : (0 : ℚ) < (all ∩ s).card := Nat.cast_pos.mpr (card_pos.mpr nonempty)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right price pos.le)
  conv_lhs => rw [split,sum_biUnion dj]
  rw [sum_mul]
  apply sum_le_sum
  intro x hx
  refine le_trans (sum_le_sum (upper x hx)) ?_
  rw [sum_const,nsmul_eq_mul,←law x hx,mul_right_comm,div_mul_cancel₀ _ pos.ne']

variable {K S : Type} (w : Layout K)
  (a : K → Accepted) (u : Setup K S)

set_option linter.constructorNameAsVariable false in
theorem part_disjoint (base : ∀ x y, u.base x = u.base y) (x y : K × Coord → Label)
    (ne : x ≠ y) : Disjoint (w.part a u x) (w.part a u y) := by
  apply disjoint_left.mpr
  intro U hx hy
  rw [part,mem_filter] at hx hy
  apply ne
  funext j
  suffices h : ∀ n : ℕ, ∀ l : K × Coord, depth l < n → x l = y l from h _ j (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro l hl; omega
  | succ n ih =>
    intro l hl
    have eq := w.earlier a u base x y l (fun k hk => ih k (by omega))
    exact (hx.2.1 l).symm.trans ((congrArg (fun i => label (U i)) eq).trans (hy.2.1 l))

#print axioms weighted_class
#print axioms part_disjoint
end
end Uniform2754.Menu.Transport.QueueSite.Layout
