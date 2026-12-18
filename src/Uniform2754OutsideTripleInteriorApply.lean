import Uniform2754OutsideTripleInteriorPrice
import Uniform2754OutsideTripleInteriorTotal
import Uniform2754OutsideTripleRepairPivot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 25000
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {α : ℕ → ℚ}

/-- Permit different sites and helper-specific rate caps. Only the total
over still available labels must satisfy the depth-dependent charge. -/
def localInterior {W : Bucket n → ℚ} (nn : ∀ a, 0 ≤ W a)
    (rates : ∀ {S L}, Available S L → ∀ e ∈ tokens,
      ∃ p : Fin n → ℚ, (∑ i ∈ S, p i) ≤ α L.length ∧
      ∀ i ∈ S, Local k t r W i e (p i)) :
    InteriorBudget k t r W (fun d _ => α d) where
  C L := mass W (realizes k t r L)
  base _ := le_rfl
  row ok e he := by
    obtain ⟨p,bnd,rate⟩ := rates ok e he
    apply le_trans (sum_le_sum fun i hi => localized ok hi (rate i hi))
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right bnd (sum_nonneg fun a _ => ite_nonneg (nn a) le_rfl)

/-- The three-assignment normalization is a common upper quote. -/
structure CommonQuote (t : ℕ) (k : Fin 3) (n : ℕ) (α : ℕ → ℚ) (G : Ticket → ℚ) where
  W : Ticket → Bucket n → ℚ
  nn : ∀ r a, 0 ≤ W r a
  paid : ∀ r a, rest t k n a r → 1 ≤ W r a
  budget : ∀ r, InteriorBudget k t r (W r) (fun d _ => α d)
  major : ∀ r, 3 * (α 0 * α 1 * α 2) * (budget r).C [] ≤ G r

theorem extraNonneg (n : ℕ) (pos : ∀ i, 0 ≤ α i) : 0 ≤ extraFactor n α :=
  div_nonneg (sum_nonneg fun _ _ => ite_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (prod_nonneg fun _ _ => pos _)) le_rfl) (by norm_num)

def commonCell {G : Ticket → ℚ} (Q : CommonQuote t k n α G)
    (hn : n ≤ 28) (hl : 3 ≤ n) (pos : ∀ i, 0 ≤ α i) :
    InteriorCell t k n G (extraFactor n α) where
  W := Q.W
  nn := Q.nn
  paid := Q.paid
  rate := fun _ d _ => α d
  P := Q.budget
  T := fun _ => chainTable hn pos
  quote r := by
    change chainFee n α 0 0 0 * (Q.budget r).C [] ≤ _
    rw [factorFee hl,mul_assoc]
    exact mul_le_mul_of_nonneg_left (Q.major r) (extraNonneg n pos)

theorem commonResidual {G : Fin 44 → Fin 3 → Fin 28 → Ticket → ℚ}
    (rate : Fin 28 → ℕ → ℚ) (pos : ∀ i d, 0 ≤ rate i d)
    (cells : ∀ j, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      Nonempty (CommonQuote j.val k (i.val+1) (rate i) (G j k i))) :
    totalResidual ≤
      (∑ j,tableCost (projected G (fun i => extraFactor (i.val+1) (rate i)) j)) + outsideEdge := by
  apply interiorTotal
  intro j h k i hi
  obtain ⟨Q⟩ := cells j h k i hi
  exact ⟨commonCell Q (by omega) (by omega) (pos i)⟩

#print axioms commonResidual
#print axioms localInterior
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
