import Uniform2754HighSourceOrderedEventOrdPremiumBaseline

/-! Identify the reference sum with a product of helper laws and the
independent cover law, retaining the full end-state value. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {q : ℕ} (k : Fin 3) (x : Ticket) (a : ℕ) (R : Finset (Fin 4))
    (H : Fin q → Ticket → Prop) (out : Ticket → RE)

def reference (p : ↥R → ℚ) (F : (Fin q → St) → ℚ) :=
  ∑ f : Fin q → RE, (∏ i, probability (fibreBox H out f i)) *
    (∑ S, maskMass p S * payout R f S) * F (fun i => (f i).e)

theorem reference_split (ho : ∀ y d, (out y).r d = true ↔ resolves k x y (a + d.val))
    (p : ↥R → ℚ) (F : (Fin q → St) → ℚ) :
    reference R H out p F = ∑ S, directSlice k x a R H
      (fun b => F (fun i => (out (b i)).e)) S * ∏ d ∈ S, p d := by
  let g := fun b : Bucket q => fun i => out (b i)
  let G := fun f : Fin q → RE => (∑ S, maskMass p S * payout R f S) *
    F (fun i => (f i).e)
  have hp : reference R H out p F = avg (fun b => Masks.ind (history H b) * G (g b)) := by
    rw [weighted_partition (history H) g G]
    apply sum_congr rfl
    intro f _
    have h : probability (fun b => history H b ∧ g b = f) =
        probability (history (fibreBox H out f)) := by
      apply prob_congr
      intro b
      exact ⟨fun hg i => ⟨hg.1 i,congrFun hg.2 i⟩,
        fun hg => ⟨fun i => (hg i).1,funext fun i => (hg i).2⟩⟩
    rw [h,historyProb,mul_assoc]
  rw [hp]
  unfold directSlice avg
  simp only [div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm (s := (univ : Finset (Finset ↥R)))]
  apply congrArg (fun v : ℚ => v / (Fintype.card (Bucket q) : ℚ))
  apply sum_congr rfl
  intro b _
  rw [sum_eq_single (missing k x a R b)]
  · unfold G
    rw [payout_missing k x a R b (g b) (fun i d => ho _ d)]
    simp only [g,eq_self,and_true]
    rw [mul_comm (∏ d ∈ missing k x a R b, p d),← mul_assoc]
  · intro S _ hs
    simp [Masks.ind,Ne.symm hs]
  · simp

#print axioms reference_split
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
