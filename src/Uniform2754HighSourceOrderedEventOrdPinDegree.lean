import Uniform2754HighSourceOrderedEventOrdPinProject
import Uniform2754HighSourceOrderedEventOrdPinCluster

/-! Substituting linear forms preserves the number of pins. In
particular one can delete singleton terms after substitution. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {α β : Type} [DecidableEq α] [DecidableEq β]

def ofDegree (n : ℕ) (f : PinFlow α) : Prop :=
  ∀ U : Finset α, U.card ≠ n → f.coeff U = 0

variable {f g : PinFlow α} {n m : ℕ}

theorem ofDegree.mul (hf : ofDegree n f) (hg : ofDegree m g) : ofDegree (n+m) (f*g) := by
  intro U hU
  rw [mul_coeff]
  refine sum_eq_zero fun A hA => ?_
  have h := card_sdiff_add_card_eq_card (mem_powerset.mp hA)
  by_cases ha : A.card = n
  · rw [hg _ (by omega),mul_zero]
  · rw [hf _ ha,zero_mul]

theorem ofDegree.prod {ι : Type} (s : Finset ι) {w : ι → PinFlow β}
    (hw : ∀ i, ofDegree 1 (w i)) : ofDegree s.card (∏ i ∈ s, w i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,card_empty]
    intro U h
    rw [one_coeff,if_neg (by intro he; exact h (he ▸ card_empty))]
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,add_comm]
    exact (hw i).mul ih

variable (D : Finset α) {w : α → PinFlow β}

omit [DecidableEq α] in
theorem project_coeff (w : α → PinFlow β) (f : PinFlow α) (A : Finset β) :
    (project D w f).coeff A =
    ∑ U ∈ D.powerset, f.coeff U * (∏ i ∈ U, w i).coeff A := by
  simp only [project,sum_coeff,C_mul_coeff]

theorem project_degree (hw : ∀ i, ofDegree 1 (w i)) (f : PinFlow α) (A : Finset β) :
    (project D w f).coeff A =
    ∑ U ∈ D.powersetCard A.card, f.coeff U * (∏ i ∈ U, w i).coeff A := by
  rw [project_coeff]
  symm
  refine sum_subset (fun U hU => mem_powerset.mpr (mem_powersetCard.mp hU).1) ?_
  intro U hU h
  have hn : A.card ≠ U.card := fun he =>
    h (mem_powersetCard.mpr ⟨mem_powerset.mp hU,he.symm⟩)
  rw [ofDegree.prod U hw A hn,mul_zero]

theorem project_cluster (hw : ∀ i, ofDegree 1 (w i)) (f : PinFlow α) :
    project D w (cluster f) = cluster (project D w f) := by
  ext A
  rw [project_degree D hw]
  change _ = if A.card = 1 then 0 else (project D w f).coeff A
  split_ifs with h
  · refine sum_eq_zero fun U hU => ?_
    have e := (mem_powersetCard.mp hU).2.trans h
    simp [cluster,e]
  · rw [project_degree D hw]
    refine sum_congr rfl fun U hU => ?_
    have e : U.card ≠ 1 := by rw [(mem_powersetCard.mp hU).2];exact h
    simp [cluster,e]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
