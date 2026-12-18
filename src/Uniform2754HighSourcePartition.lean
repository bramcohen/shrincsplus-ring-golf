import Uniform2754HighSourceAssigned
import Uniform2754HighSourceEndpoint

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset Paired
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def whole (i h : ℕ) : Occurrence := fun k _ a x =>
  deepAt i k _ a x ∧ completeAt k a x i h
def partialAt (i h : ℕ) : Occurrence := fun k _ a x =>
  deepAt i k _ a x ∧ ¬completeAt k a x i h

variable (k : Fin 3) {n i h : ℕ} {a : Bucket n} {x : Ticket}

theorem chooseWhole (e : whole i h k n a x) (hh : h≤11) :
    ∃ xs, Cover.Complete (firstFrame k x i) (Event.tapes k a) (i+1) h xs ∧
      3≤xs.length ∧ feeProduct (Event.path k x) (Event.tapes k a) i xs := by
  obtain ⟨xs,u⟩ := Cover.physical _ _ _ _ e.2
  exact ⟨xs,u,Cover.three u hh e.1.2.2.2.1,once u hh⟩

theorem choosePartial (e : partialAt i h k n a x) (hh : h≤45-i) :
    ∃ z, 0≤z ∧ z < size h ∧
      ¬(firstFrame k x i).blocked (Event.tapes k a) (i+1) h z ∧
      (firstFrame k x i).openSite (Event.tapes k a) (i+1) (45-i) h z := by
  have u := e.2
  unfold completeAt at u
  push Not at u
  obtain ⟨z,d,f,g⟩ := u
  exact ⟨z,d,f,g,(firstCone k a x e.1 h hh z d f).resolve_left g⟩

theorem partition (n i h : ℕ) :
    occurrenceCost (deepAt i) k n =
    occurrenceCost (whole i h) k n + occurrenceCost (partialAt i h) k n := by
  unfold occurrenceCost
  rw [←avgPlus]
  apply congrArg avg
  funext b
  rw [←mul_add,←avgPlus]
  apply congrArg (fun y => Load.unitCap k * avg y)
  funext y
  by_cases e : completeAt k b y i h <;> simp [Masks.ind,whole,partialAt,e]

theorem targetCost (n : ℕ) (A : Occurrence) :
    occurrenceCost A k n = Load.unitCap k *
      avg (fun x => probability (fun b : Bucket n => A k n b x)) := by
  rw [occurrenceCost,avgTimes,swapAvg (fun b x => Masks.ind (A k n b x))]
  rfl

theorem bucketUnion {Ω α : Type} [Fintype Ω] (A : Ω → Prop) (s : Finset α)
    (B : α → Ω → Prop) (C : α → ℚ) (cov : ∀ x, A x → ∃ i ∈ s, B i x)
    (each : ∀ i ∈ s, probability (B i) ≤ C i) :
    probability A ≤ ∑ i ∈ s, C i := by
  refine le_trans ?_ (sum_le_sum each)
  unfold probability avg
  rw [←sum_div,sum_comm (s:=s)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  have nn (i : α) (_ : i∈s) : 0 ≤ Masks.ind (B i x) := by
    unfold Masks.ind
    split <;> norm_num
  by_cases h : A x
  · obtain ⟨i,hi,hx⟩ := cov x h
    simpa only [Masks.ind,if_pos h,if_pos hx] using single_le_sum nn hi
  rw [show Masks.ind (A x)=0 from if_neg h]
  exact sum_nonneg nn

theorem casesCost (n : ℕ) (A : Occurrence) {α : Type} (s : Ticket → Finset α)
    (B : Ticket → α → Bucket n → Prop) (C : Ticket → α → ℚ)
    (cover : ∀ x b, A k n b x → ∃ j ∈ s x, B x j b)
    (each : ∀ x j, j∈s x → probability (B x j) ≤ C x j) :
    occurrenceCost A k n ≤ Load.unitCap k * avg (fun x => ∑ j ∈ s x, C x j) := by
  rw [targetCost]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  exact avgMono (fun x => bucketUnion _ (s x) (B x) (C x) (cover x) (each x))
#print axioms chooseWhole
#print axioms choosePartial
#print axioms casesCost
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
