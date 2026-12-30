import Uniform2752InteriorParamTrace

/-! One alternative retains its dated strings, including ties. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival
open Finset
set_option autoImplicit false
noncomputable section
variable {D : Type} [Fintype D] {m : ℕ}

structure StringLaw (X : Type) [Fintype X] where
  weight : X → ℚ
  price : ℚ
  pos : ∀ x, 0 ≤ weight x
  bound : ∑ x, weight x ≤ price

def mandatoryLaw (p : D → ℚ) (P c factor : ℚ)
    (cap : ∀ d, p d ≤ P) (pos : 0 ≤ factor)
    (order : (Fin m → D) → Equiv.Perm (Fin m))
    (w : (Fin m → D) → ℚ) (nn : ∀ xs, 0 ≤ w xs) : StringLaw (Fin m → D) where
  weight xs := (factor * w xs * ∏ i, net (p (xs (order xs i))) c i.val) / divisor 2048 m
  price := factor * (((∑ xs, w xs) / divisor 2048 m) * ∏ i : Fin m, net P c i.val)
  pos xs := div_nonneg (mul_nonneg (mul_nonneg pos (nn xs))
    (prod_nonneg fun _ _ => le_max_right _ _)) (by unfold divisor; positivity)
  bound := by
    rw [← Finset.sum_div]
    exact mandatoryRow p P c factor cap pos order w nn

def ordinaryLaw (p : D → ℚ) (P c : ℚ) (cap : ∀ d, p d ≤ P)
    (order : (Fin (m+1) → D) → Equiv.Perm (Fin (m+1)))
    (w : (Fin (m+1) → D) → ℚ) (nn : ∀ xs, 0 ≤ w xs) : StringLaw (Fin (m+1) → D) where
  weight xs := w xs * bill p c xs (order xs) / divisor 2048 (m+1)
  price := ∑ d, forced 2048 w d * net (p d) c 0 / (2*2048*(m+1)) * tail (n := m) P c
  pos xs := div_nonneg (mul_nonneg (nn xs)
    (prod_nonneg fun _ _ => le_max_right _ _)) (by unfold divisor; positivity)
  bound := by
    rw [← Finset.sum_div]
    exact ordinaryRow p P c cap order w nn

def emptyLaw (w : (Fin 0 → D) → ℚ) (nn : ∀ xs, 0 ≤ w xs) : StringLaw (Fin 0 → D) where
  weight xs := w xs / divisor 2048 0
  price := w Fin.elim0
  pos xs := div_nonneg (nn xs) (by unfold divisor; positivity)
  bound := by
    rw [← Finset.sum_div]
    exact (emptyRow w).le

def alternatives {A : Type} [Fintype A] {X : A → Type} [∀ a, Fintype (X a)]
    (law : ∀ a, StringLaw (X a)) : StringLaw (Σ a, X a) where
  weight x := (law x.1).weight x.2
  price := ∑ a, (law a).price
  pos x := (law x.1).pos x.2
  bound := by
    rw [Fintype.sum_sigma]
    exact sum_le_sum fun a _ => (law a).bound

#print axioms mandatoryLaw
#print axioms ordinaryLaw
#print axioms emptyLaw
#print axioms alternatives
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival
