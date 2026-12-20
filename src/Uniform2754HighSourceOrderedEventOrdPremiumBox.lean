import Uniform2754HighSourceOrderedEventOrdPremiumValid

/-! Compare the real block event in a readout box with the independent
cover contribution to the ordered bucket kernel. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {q : ℕ} (k : Fin 3) (x : Ticket) (a : ℕ) (R : Finset (Fin 4))

def blockMask (b : Bucket q) := openMask k (Event.path k x) (blockDay a R) b

def payout (f : Fin q → RE) (S : Finset ↥R) :=
  Gfun R (fun _ => 1) (combined R f S)

theorem valid_box (H : Fin q → Ticket → Prop) (f : Fin q → RE)
    (hf : ∀ b : Bucket q, history H b →
      ∀ i d, (f i).r d = true ↔ resolves k x (b i) (a + d.val))
    (premium : ↥R → ℚ)
    (hcomp : ∀ V : Finset ↥R → ℚ, (∀ S, V ∅ ≤ V S) →
      ∑ S, jointMass (history H) (blockMask k x a R) S * V S ≤
        probability (history H) * ∑ S, maskMass premium S * V S) :
    probability (fun b : Bucket q => history H b ∧ BlockValid k x a R b) ≤
      probability (history H) * ∑ S, maskMass premium S * payout R f S := by
  apply le_trans _ (hcomp (payout R f) (combined_base R f))
  let c := fun S => resolvedEvent R (fun o => (combined R f S o).r)
  have part := prob_partition (history H) (blockMask k x a R) c
  apply le_trans (b := probability (fun b => history H b ∧ c (blockMask k x a R b)))
  · exact probMono fun b h => ⟨h.1,valid_combined k x a R b f (hf b h.1) h.2⟩
  rw [← part]
  apply sum_le_sum
  intro S _
  by_cases hs : resolvedEvent R (fun o => (combined R f S o).r) <;>
    simp [c, payout, Gfun, jointMass, hs]

#print axioms valid_box
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
