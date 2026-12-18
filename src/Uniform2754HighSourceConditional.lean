import Uniform2754HighSourcePrefix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Finset Contacts Batch PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {n : ℕ}
def probability {A : Type} [Fintype A] (P : A → Prop) := avg (fun x => Masks.ind (P x))

theorem probNN {A : Type} [Fintype A] (P : A → Prop) : 0 ≤ probability P := by
  unfold probability avg
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro x _
  unfold Masks.ind
  split <;> norm_num

theorem probMono {A : Type} [Fintype A] {P Q : A → Prop} (h : ∀ x, P x → Q x) :
    probability P ≤ probability Q := by
  apply avgMono
  intro x
  unfold Masks.ind
  split_ifs <;> first | norm_num | exact h x ‹_›
  exact h x ‹_› |> ‹¬Q x›

def history (H : Fin n → Ticket → Prop) (a : Bucket n) := ∀ i, H i (a i)

theorem historyProb (H : Fin n → Ticket → Prop) :
    probability (history H) = ∏ i, probability (H i) := by
  have h (a : Bucket n) : univ ⊆ liveSet univ H a ↔ history H a := by
    simp [history,liveSet,subset_iff]
  simpa only [probability,h] using prescribed univ univ (Subset.refl _) H

theorem historyHit (s t : Finset (Fin n)) (ht : t ⊆ s)
    (H P : Fin n → Ticket → Prop) (r : Fin n → ℚ)
    (hit : ∀ i ∈ s, probability (fun x => H i x ∧ P i x) ≤ probability (H i) * r i) :
    probability (fun a => history H a ∧ t ⊆ liveSet s P a) ≤
      probability (history H) * ∏ i ∈ t, r i := by
  let Q := fun i x => H i x ∧ (i ∈ t → P i x)
  have eq : (fun a => history H a ∧ t ⊆ liveSet s P a) = history Q := by
    funext a
    apply propext
    constructor
    · exact fun z i => ⟨z.1 i, fun m => (mem_filter.mp (z.2 m)).2⟩
    exact fun z => ⟨fun i => (z i).1, fun i m => mem_filter.mpr ⟨ht m,(z i).2 m⟩⟩
  rw [eq,historyProb,historyProb,←prod_sdiff (subset_univ t),←prod_sdiff (subset_univ t)
    (f:=fun i => probability (H i)),mul_assoc,←prod_mul_distrib]
  have out : ∏ i ∈ univ \ t, probability (Q i) = ∏ i ∈ univ \ t, probability (H i) := by
    apply prod_congr rfl
    intro i hi
    simp [Q,(mem_sdiff.mp hi).2]
  rw [out]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => probNN _)
  apply prod_le_prod (fun i _ => probNN _)
  intro i hi
  simpa only [Q,hi,true_implies] using hit i (ht hi)

theorem historyTail (s : Finset (Fin n)) (H P : Fin n → Ticket → Prop) (r : Fin n → ℚ)
    (hr : ∀ i, 0≤r i) (d late : ℕ) (E : ℚ) (mass : ∑ i ∈ s, r i ≤ 16*(2*E+late/2048))
    (hit : ∀ i ∈ s, probability (fun x => H i x ∧ P i x) ≤ probability (H i) * r i) :
    probability (fun a => history H a ∧ d≤(liveSet s P a).card) ≤
      probability (history H) * min 1 ((16*(2*E+late/2048))^d / d.factorial) := by
  rw [mul_min_of_nonneg _ _ (probNN _),mul_one]
  apply le_min (probMono (fun _ h => h.1))
  have bound : subsetCost s r d ≤ (16*(2*E+late/2048))^d / d.factorial :=
    (subsetFactorial s r hr d).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sum_nonneg fun i _ => hr i) mass d) (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (probNN _))
  rw [subsetCost,mul_sum]
  refine le_trans ?_ (sum_le_sum (fun t ht => historyHit s t (mem_powersetCard.mp ht).1 H P r hit))
  unfold probability avg
  rw [←sum_div,sum_comm (s:=s.powersetCard d)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro a _
  have nn (t : Finset (Fin n)) (_ : t ∈ s.powersetCard d) :
      0 ≤ Masks.ind (history H a ∧ t ⊆ liveSet s P a) := by
    unfold Masks.ind
    split <;> norm_num
  by_cases h : history H a ∧ d≤(liveSet s P a).card
  · obtain ⟨t,ht,card⟩ := exists_subset_card_eq h.2
    have hm := mem_powersetCard.mpr (And.intro (Subset.trans ht (filter_subset _ s)) card)
    simpa only [Masks.ind,if_pos h,if_pos (And.intro h.1 ht)] using (single_le_sum nn hm)
  rw [show Masks.ind (history H a ∧ d≤(liveSet s P a).card)=0 from if_neg h]
  exact sum_nonneg nn
#print axioms historyTail
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
