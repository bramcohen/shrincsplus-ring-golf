import Uniform2752InteriorBandRank

/-! A surcharge is paid only once per donor. Distinct tails are
essential in this comparison, before allowing repeated direct choices. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
  {M : Model ι ρ} {H : ρ → ℚ} {P : ι → ℚ} {v : ρ} {I : Finset ρ}

def reduced (M : Model ι ρ) (a : ι → ℚ) (y : ι) (o : Option ι) :=
  M.edge o y / o.elim 1 a

def Fixed (m K : Finset ι) (g : ι → Option ι) : Prop :=
  (∀ y, g y ≠ none ↔ y ∈ K) ∧ (∀ y x, g y = some x → x ∈ m) ∧
    (∀ y z x, g y = some x → g z = some x → y = z)

variable {a : ι → ℚ} {m K : Finset ι} {g : ι → Option ι}

theorem reduced_nonneg (h : M.Hyp H P) (a1 : ∀ x, 1 ≤ a x) (y : ι) (o : Option ι) :
    0 ≤ M.reduced a y o := by
  apply div_nonneg (edge_nonneg h _ _)
  cases o with
  | none => exact zero_le_one
  | some x => exact zero_le_one.trans (a1 x)

theorem Fixed.pay (h : M.Hyp H P) (a1 : ∀ x, 1 ≤ a x) (hg : Fixed m K g) :
    ∏ y ∈ K, M.edge (g y) y ≤ (∏ x ∈ m, a x) * ∏ y ∈ K, M.reduced a y (g y) := by
  have sub : tails g ⊆ m := by
    intro x hx
    obtain ⟨y,e⟩ := (mem_filter.mp hx).2
    exact hg.2.1 y x e
  have price : ∏ x ∈ tails g, a x ≤ ∏ x ∈ m, a x :=
    prod_le_prod_of_subset_of_one_le sub (fun x _ => zero_le_one.trans (a1 x)) (fun x _ _ => a1 x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right price
    (prod_nonneg fun y _ => reduced_nonneg h a1 y (g y)))
  have eq : ∏ y, (g y).elim 1 a = ∏ y ∈ K, (g y).elim 1 a := by
    symm
    apply prod_subset (subset_univ _)
    intro y _ hy
    rw [not_ne_iff.mp (mt (hg.1 y).mp hy)]
    rfl
  rw [prod_tails a g hg.2.2,eq,← prod_mul_distrib]
  refine le_of_eq (prod_congr rfl fun y hy => ?_)
  obtain ⟨x,ex⟩ := Option.ne_none_iff_exists'.mp ((hg.1 y).mpr hy)
  simp only [reduced,ex,Option.elim_some]
  rw [mul_div_cancel₀ _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (a1 x)))]

#print axioms Fixed.pay
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
