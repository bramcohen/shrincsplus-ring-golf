import Uniform2754HighSourceOrderedEventOrdPremiumBox

/-! Partition a real ordered block by helper readouts. The cover comparison
is needed only inside boxes with positive mass. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {q : ℕ} (k : Fin 3) (x : Ticket) (a : ℕ) (R : Finset (Fin 4))
    (H : Fin q → Ticket → Prop) (out : Ticket → RE)

def fibreBox (f : Fin q → RE) (i : Fin q) (y : Ticket) : Prop :=
  H i y ∧ out y = f i

theorem weighted_partition {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (E : A → Prop) (g : A → B) (F : B → ℚ) :
    avg (fun b => Masks.ind (E b) * F (g b)) =
      ∑ f, probability (fun b => E b ∧ g b = f) * F f := by
  unfold probability avg
  simp only [div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm (s := (univ : Finset B))]
  congr 1
  apply sum_congr rfl
  intro b _
  rw [sum_eq_single (g b)]
  · simp
  · intro f _ hf
    simp [Masks.ind, Ne.symm hf]
  · simp

theorem valid_sum (ho : ∀ y d, (out y).r d = true ↔ resolves k x y (a + d.val))
    (premium : ↥R → ℚ)
    (hcomp : ∀ f : Fin q → RE, 0 < probability (history (fibreBox H out f)) →
      ∀ V : Finset ↥R → ℚ, (∀ S, V ∅ ≤ V S) →
      ∑ S, jointMass (history (fibreBox H out f)) (blockMask k x a R) S * V S ≤
        probability (history (fibreBox H out f)) * ∑ S, maskMass premium S * V S)
    (F : (Fin q → St) → ℚ) (hF : ∀ z, 0 ≤ F z) :
    avg (fun b : Bucket q => Masks.ind (history H b ∧ BlockValid k x a R b) *
        F (fun i => (out (b i)).e)) ≤
      ∑ f : Fin q → RE, (∏ i, probability (fibreBox H out f i)) *
        (∑ S, maskMass premium S * payout R f S) * F (fun i => (f i).e) := by
  let E := fun b : Bucket q => history H b ∧ BlockValid k x a R b
  let g := fun b : Bucket q => fun i => out (b i)
  rw [weighted_partition E g (fun f => F (fun i => (f i).e))]
  apply sum_le_sum
  intro f _
  apply mul_le_mul_of_nonneg_right _ (hF _)
  rw [← historyProb]
  have hs : probability (fun b => E b ∧ g b = f) ≤
      probability (fun b => history (fibreBox H out f) b ∧ BlockValid k x a R b) :=
    probMono fun b h => ⟨fun i => ⟨h.1.1 i,congrFun h.2 i⟩,h.1.2⟩
  apply hs.trans
  rcases (probNN (history (fibreBox H out f))).eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact (probMono (fun _ hb => hb.1)).trans h.ge
  refine valid_box k x a R _ f ?_ premium (hcomp f h)
  intro b hb i d
  rw [← (hb i).2]
  exact ho _ _

#print axioms valid_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
