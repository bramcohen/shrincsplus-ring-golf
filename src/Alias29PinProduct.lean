import Alias29PinSchedule
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paths Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {X H : Type} [Fintype H] [DecidableEq H] {p : X → Path} {T : H → Finset X}
    {M : H → ℚ} {b u : ℕ} {key : X → Fin u} {w : Path} {g : H → Status}
def box (p : X → Path) (T : H → Finset X) (l : H → List Pin) :=
  Fintype.piFinset (fun j => (T j).filter (fun x => visits (p x) (l j)))
def price (u b : ℕ) (g : H → Status) (l : H → List Pin) :=
  ∏ j, schedule u b (g j) (l j)
theorem productBound (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, Paired.History p key w (T j) b (M j) (g j))
    (l : H → List Pin) (hl : ∀ j, valid 0 (l j)) :
    ((box p T l).card:ℚ) ≤ (∏ j, M j)*price u b g l := by
  rw [box,Fintype.card_piFinset,Nat.cast_prod,price,←prod_mul_distrib]
  apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
  intro j _
  exact scheduled hu hw (old j) (filter_subset _ _) _ (hl j) (fun _ hx => (mem_filter.mp hx).2)
theorem bill {I : Type} (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, Paired.History p key w (T j) b (M j) (g j))
    (s : Finset I) (l : I → H → List Pin) (cost : I → ℚ)
    (hl : ∀ i ∈ s, ∀ j, valid 0 (l i j)) (hc : ∀ i ∈ s, 0≤cost i)
    (F : (H → Path) → ℚ)
    (dom : ∀ x ∈ Fintype.piFinset T, F (p ∘ x) ≤
      ∑ i ∈ s, if ∀ j, visits (p (x j)) (l i j) then cost i else 0) :
    ∑ x ∈ Fintype.piFinset T, F (p ∘ x) ≤ (∏ j, M j)*(∑ i ∈ s, price u b g (l i)*cost i) := by
  refine (sum_le_sum dom).trans ?_
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i hi
  have e : ((Fintype.piFinset T).filter (fun x => ∀ j, visits (p (x j)) (l i j))) = box p T (l i) := by
    ext x
    simp only [mem_filter,Fintype.mem_piFinset,box,forall_and]
  rw [←sum_filter,e,sum_const,nsmul_eq_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (productBound hu hw old _ (hl i hi)) (hc i hi)
#print axioms bill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
