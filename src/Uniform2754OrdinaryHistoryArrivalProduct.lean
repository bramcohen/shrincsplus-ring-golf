import Uniform2754OrdinaryHistoryArrivalFactor
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {u b : ℕ} {key : X → Fin u}
    {w : Path} {Z : H → Finset X} {M : H → ℚ} {g : H → Status} {z : ℚ} {m : Mask}

omit [DecidableEq H] in
theorem roleNumber (a : Labeling m H) :
    (univ.filter fun j => role a j ≠ none).card = m.card*2 := by
  have eq : (univ.filter fun j => role a j ≠ none) = univ.map a := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_map]
    rw [role]
    split <;> simp_all only [ne_eq,reduceCtorEq,not_false_eq_true,not_true_eq_false]
  rw [eq,card_map,card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool]

def count (g : H → Status) (r : H → Choice) :=
  (univ.filter fun j => (g j).live=false ∧ (r j).shape≠.dark).card

theorem countBound (a : Labeling m H) (r : H → Choice) :
    count g r ≤ (univ.filter fun j => extra (role a j) (g j) (r j)).card + m.card*2 := by
  rw [← roleNumber a]
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro j hj
  by_cases l : role a j = none
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,l,(mem_filter.mp hj).2⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,l⟩)

theorem markCost (g : Status) (u b : ℕ) (d : Bool) (r : Choice) :
    cost g u b d r ≤ cost g u b false r := by
  unfold cost
  split
  · exact le_rfl
  apply mul_le_mul_of_nonneg_left _ (by have := g.ratePos u b r.shape.first;positivity)
  have h := (allPaid r).1
  norm_cast
  cases d <;> rcases h with h|h|h <;> simp [prepaid,h]

theorem inflation (hz : 1 ≤ z) (a : Labeling m H) (r : H → Choice) (v : H → Bool)
    {k : ℕ} (h : k + m.card*2 ≤ count g r) :
    (∏ j,cost (g j) u b (v j) (r j)) * z^k ≤
      ∏ j,single u b z (role a j) (g j) (r j) := by
  unfold single
  rw [prod_mul_distrib,←prod_filter,prod_const]
  have hz' : 0 ≤ z := by linarith
  exact mul_le_mul (prod_le_prod (fun _ _ => costPos ..) (fun _ _ => markCost ..))
    (pow_le_pow_right₀ hz (by have := countBound (g:=g) a r;omega)) (by positivity)
    (prod_nonneg fun _ _ => costPos ..)

theorem factorPos (hz : 0 ≤ z) (g : Status) (f : Fin 4 → Bool) (l : Role) :
    0 ≤ factor u b z l g f := by
  apply sum_nonneg
  intro j _
  unfold single
  apply mul_nonneg (costPos ..)
  split <;> positivity

omit [DecidableEq H] in
theorem factorBound (hu : Width u) (old : ∀ j,History p key w (Z j) b (M j) (g j))
    (hz : 0 ≤ z) (a : Labeling m H) (f : Fin 4 → Bool) :
    (∏ j,factor u b z (role a j) (g j) f) ≤
      (1+z/32)^Fintype.card H * (1/64:ℚ)^(m.card*2) := by
  rw [←roleNumber a,←prod_const,prod_filter,←card_univ,←prod_const,←prod_mul_distrib]
  apply prod_le_prod (fun _ _ => factorPos hz ..)
  intro j _
  cases he : role a j with
  | none =>
    rw [if_neg (by simp),mul_one]
    cases h : (g j).live with
    | false => exact free hu (old j) hz h f
    | true =>
      have e : g j=.centered := by cases t : g j <;> simp [t,Status.live] at h ⊢
      rw [e,center]
      linarith
  | some l =>
    rw [if_pos (by simp)]
    exact (reserved hu (old j) l f).trans (by linarith)

#print axioms factorBound
#print axioms inflation
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
