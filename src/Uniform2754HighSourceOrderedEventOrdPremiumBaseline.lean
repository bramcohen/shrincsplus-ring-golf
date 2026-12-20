import Uniform2754HighSourceOrderedEventOrdPremiumMissing
import Uniform2754HighSourceOrderedEventOrdPremiumProduct

/-! The independent cover kernel pays a product exactly on the missing
days. Its empty-mask slice is the physical all-Direct contribution. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {q : ℕ} (k : Fin 3) (x : Ticket) (a : ℕ) (R : Finset (Fin 4))

theorem payout_missing (b : Bucket q) (f : Fin q → RE)
    (hf : ∀ i d, (f i).r d = true ↔ resolves k x (b i) (a + d.val))
    (p : ↥R → ℚ) :
    ∑ S, maskMass p S * payout R f S =
      ∏ d ∈ missing k x a R b, p d := by
  rw [← mask_superset]
  apply sum_congr rfl
  intro S _
  have e : resolvedEvent R (fun o => (combined R f S o).r) ↔ missing k x a R b ⊆ S := by
    constructor
    · intro he d hd
      obtain ⟨o,ho⟩ := he d d.property
      cases o with
      | none =>
        change decide (∃ i ∈ S, i.val = d.val) = true at ho
        obtain ⟨i,hi,eq⟩ := of_decide_eq_true ho
        exact (Subtype.ext eq : i = d) ▸ hi
      | some i => exact ((mem_filter.mp hd).2 ⟨i,(hf i d).mp ho⟩).elim
    · intro hs d hd
      by_cases hr : ∃ i, resolves k x (b i) (a + d.val)
      · obtain ⟨i,hi⟩ := hr
        exact ⟨some i, (hf i d).mpr hi⟩
      · have hm : (⟨d,hd⟩ : ↥R) ∈ missing k x a R b :=
          mem_filter.mpr ⟨mem_univ _,hr⟩
        exact ⟨none,decide_eq_true ⟨⟨d,hd⟩,hs hm,rfl⟩⟩
  simp only [payout,Gfun,mul_one]
  by_cases h : missing k x a R b ⊆ S
  · rw [if_pos (e.mpr h),if_pos h,mul_one]
  · rw [if_neg (mt e.mp h),if_neg h,mul_zero]

def directSlice (H : Fin q → Ticket → Prop) (F : Bucket q → ℚ) (S : Finset ↥R) :=
  avg (fun b => Masks.ind (history H b ∧ missing k x a R b = S) * F b)

theorem empty_slice (H : Fin q → Ticket → Prop) (F : Bucket q → ℚ) :
    jointSlice k x a R H F ∅ = directSlice k x a R H F ∅ := by
  simp [jointSlice,directSlice]

#print axioms payout_missing
#print axioms empty_slice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
