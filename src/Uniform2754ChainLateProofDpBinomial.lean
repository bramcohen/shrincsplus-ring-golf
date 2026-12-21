import Uniform2754ChainLateProofFactor
import Uniform2754ChainLateProofTraceCover

/-! Group the initial labeled subsets by size. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
namespace StopCover
variable {n : ℕ} {A : Type} [Fintype A] [Nonempty A]

def selectedSet (P : A → Prop) (y : Fin n → A) :=
  univ.filter fun i => P (y i)

theorem select_prob (P : A → Prop) (S : Finset (Fin n)) :
    probability (fun y => selectedSet P y = S) =
      probability P ^ S.card * probability (fun a => ¬P a) ^ (n - S.card) := by
  let g := fun i : Fin n => fun a => Masks.ind (if i ∈ S then P a else ¬P a)
  have h (y : Fin n → A) : Masks.ind (selectedSet P y = S) = ∏ i, g i (y i) := by
    unfold Masks.ind
    split
    next e =>
      symm
      apply prod_eq_one
      intro i _
      have m : P (y i) ↔ i ∈ S := by rw [←e]; simp [selectedSet]
      simp [g,Masks.ind,m]
    next ne =>
      obtain ⟨i,off⟩ := not_forall.mp (mt Finset.ext ne)
      simp only [selectedSet,mem_filter,mem_univ,true_and] at off
      symm
      apply prod_eq_zero (mem_univ i)
      by_cases m : i ∈ S <;> simp [g,Masks.ind,m] at off ⊢ <;> simp [off]
  unfold probability
  simp_rw [h]
  rw [productMean g,←prod_sdiff (subset_univ S),mul_comm]
  congr 1
  · have eq : (∏ i ∈ S, avg (g i)) = ∏ _i ∈ S, avg (fun a => Masks.ind (P a)) := by
      apply prod_congr rfl
      intro i hi
      simp [g,hi]
    rw [eq,prod_const]
  · have eq : (∏ i ∈ univ \ S, avg (g i)) =
        ∏ _i ∈ univ \ S, avg (fun a => Masks.ind (¬P a)) := by
      apply prod_congr rfl
      intro i hi
      simp [g,(mem_sdiff.mp hi).2]
    rw [eq,prod_const,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]

theorem select_mean (P : A → Prop) (f : ℕ → ℚ) (n : ℕ) :
    avg (fun y : Fin n → A => f (selectedSet P y).card) =
      ∑ i ∈ range (n+1), (n.choose i : ℚ) *
        (probability P ^ i * probability (fun a => ¬P a) ^ (n-i) * f i) := by
  let U := (univ : Finset (Fin n)).powerset
  let F := fun (S : Finset (Fin n)) (y : Fin n → A) => Masks.ind (selectedSet P y = S) * f S.card
  have eq (y : Fin n → A) : f (selectedSet P y).card = ∑ S ∈ U, F S y := by
    simp [F,U,Masks.ind,ite_mul]
  simp_rw [eq]
  rw [average_sum U F]
  have term (S : Finset (Fin n)) : avg (F S) =
      probability P ^ S.card * probability (fun a => ¬P a) ^ (n-S.card) * f S.card := by
    rw [←select_prob P S]
    unfold probability avg F
    rw [←sum_mul,div_mul_eq_mul_div]
  simp_rw [term]
  unfold U
  rw [sum_powerset,card_univ,Fintype.card_fin]
  apply sum_congr rfl
  intro i _
  rw [sum_powersetCard i _ (fun m => probability P ^ m *
    probability (fun a => ¬P a) ^ (n-m) * f m),nsmul_eq_mul,card_univ,Fintype.card_fin]

#print axioms select_prob
#print axioms select_mean
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
