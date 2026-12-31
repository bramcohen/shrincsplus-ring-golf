import Uniform2752LargeSweepChain
import Mathlib.Algebra.Order.Ring.Basic

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

open _root_.Short2755.Primary.RootGame.Alias29.Contacts

/-- Probability allowance for a fresh off-center label. The second
term removes the guaranteed contribution from the excluded owner. -/
def freshRate (width n : ℕ) : ℚ :=
  ((ceiling (width * 2^n) - 2^n/2049 : ℕ) : ℚ) / ((↑(width-1 : ℕ) : ℚ) * 2^n)

theorem fresh_rate {width n u x y : ℕ} (hx : x < width) (hy : y < 2049)
    (nu : n ≤ u) :
    (1 / ((width-1 : ℕ) : ℚ)) * ((firstFiber width n x y).card / (2:ℚ)^u) ≤
      freshRate width n / 2^(u-n) := by
  unfold freshRate
  rw [div_mul_div_comm,one_mul,← div_mul_eq_div_div,mul_assoc,← pow_add,
    Nat.add_sub_of_le nu]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast firstCap (n := n) hx hy

def labelBudget (width n : ℕ) := max (1/2048 : ℚ) (freshRate width n)

theorem total_budget {L : Type} [Fintype L] (width n : ℕ) :
    (∑ _l : L, labelBudget width n) =
      max ((Fintype.card L : ℚ) / 2048) (Fintype.card L * freshRate width n) := by
  rw [sum_const,card_univ,nsmul_eq_mul,labelBudget]
  rw [mul_max_of_nonneg _ _ (by positivity)]
  simp [div_eq_mul_inv]

theorem fresh_le_budget {width n u x y : ℕ} (hx : x < width) (hy : y < 2049)
    (nu : n ≤ u) :
    (1 / ((width-1 : ℕ) : ℚ)) * ((firstFiber width n x y).card / (2:ℚ)^u) ≤
      labelBudget width n / 2^(u-n) :=
  (fresh_rate hx hy nu).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
variable {Y : Type} {p : Y → Path} {μ : Y → ℚ} {S T : Finset Y}
  {D u n width omitSite dst : ℕ} {c : ℚ}

theorem first_witness (owner : Y → Fin width) (hx : omitSite < width) (hy : dst < 2049)
    (old : TapeCap p μ owner S D 0 (1 / ((width-1 : ℕ) : ℚ)))
    (sub : T ⊆ S) (nu : n ≤ u) (ud : u ≤ D)
    (src : ∀ x ∈ T, ((p x).site 0).val = (owner x).val)
    (off : ∀ x ∈ T, (owner x).val ≠ omitSite)
    (arrive : ∀ x ∈ T, ((p x).site n).val = dst)
    (fixed : ∀ x ∈ T, ∀ y ∈ T, ∀ i, n ≤ i → i < u → (p x).dir i = (p y).dir i)
    (hs : List Hop) (rest : followsTape p T D u hs)
    (price : labelBudget width n / 2^(u-n) * (hs.map Hop.price).prod ≤ c) :
    witnessed p μ T D c := by
  refine Or.inr ⟨u,_,hs,ud,tape_first owner old sub nu ud src off arrive fixed,rest,?_⟩
  apply le_trans _ price
  apply mul_le_mul_of_nonneg_right (fresh_le_budget hx hy nu)
  have step (a : Hop) : 0 ≤ a.price := by
    unfold Hop.price Leg.mass
    split <;> positivity
  clear rest price
  induction hs with
  | nil => simp
  | cons a hs ih => exact mul_nonneg (step a) ih

#print axioms first_witness
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
