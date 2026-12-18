import Uniform2754HighSourceEarly
import Uniform2754HighSourceOrdered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
variable (k : Fin 3) {n : ℕ}

def pass (x y : Ticket) :=
  Event.owner k y = Event.owner k x →
    Event.turn y 0 = Event.turn x 0 ∧ Event.digits y 0 < Event.digits x 0

theorem passPower (x : Ticket) (m : ℕ) :
    probability (fun a : Bucket m => directMiss k a x) = (probability (pass k x))^m := by
  have h : (fun a : Bucket m => directMiss k a x) =
      history (fun _ : Fin m => pass k x) := by
    funext a
    exact propext (noDirect k a x)
  rw [h,historyProb,prod_const,card_univ,Fintype.card_fin]

theorem firstAssignment (S : Finset (Fin n)) (x : Ticket) (P : Fin n → Ticket → Prop)
    (hit : ∀ i ∈ S, probability (P i) ≤ 1/2048) :
    probability (fun a : Bucket n => directMiss k a x ∧ ∀ i ∈ S, P i (a i)) ≤
    (1/2048)^S.card * probability (fun a : Bucket (n-S.card) => directMiss k a x) := by
  let Q := fun i => if i∈S then P i else pass k x
  refine le_trans (probMono (Q:=history Q) ?_) ?_
  · intro a h i
    by_cases b : i∈S
    · simpa only [Q,if_pos b] using h.2 i b
    simp only [Q,if_neg b]
    exact (noDirect k a x).mp h.1 i
  rw [historyProb,passPower,←prod_sdiff (subset_univ S),mul_comm _ ((probability _)^_)]
  have u : ∏ i ∈ univ \ S, probability (Q i) = probability (pass k x)^(n-S.card) := by
    have eq (i : Fin n) (hi : i ∈ univ \ S) :
        probability (Q i)=probability (pass k x) := by simp [Q,(mem_sdiff.mp hi).2]
    rw [prod_congr rfl eq,prod_const,card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin]
  rw [u]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (probNN _) _)
  rw [←prod_const]
  apply prod_le_prod (fun _ _ => probNN _)
  intro i hi
  simpa only [Q,if_pos hi] using hit i hi

theorem tightAverage (S : Finset (Fin n)) (P : Ticket → Fin n → Ticket → Prop)
    (hit : ∀ x i, i ∈ S → probability (P x i) ≤ 1/2048) :
    avg (fun x : Ticket => probability (fun a : Bucket n =>
      directMiss k a x ∧ ∀ i ∈ S, P x i (a i))) ≤
      (1/2048)^S.card * initialRate topHist 8 (Event.width k) (n-S.card) 0 1 := by
  have e : initialRate topHist 8 (Event.width k) (n-S.card) 0 1 =
      avg (fun x => probability (fun a : Bucket (n-S.card) => directMiss k a x)) := by
    rw [←orderedEq]
    simp [ordered,marked,weight,probability]
  rw [e,←avgTimes]
  exact avgMono (fun x => firstAssignment k S x (P x) (hit x))

theorem tightMarkers (S : Finset (Fin n)) (z : Ticket → Fin n → Cover.Mark (Fin n))
    (legal : ∀ x i, i ∈ S → 0≤(z x i).x ∧ (z x i).x ≤ size (z x i).i ∧ 1+(z x i).i ≤ 44) :
    avg (fun x : Ticket => probability (fun a : Bucket n => directMiss k a x ∧
      ∀ i ∈ S, matchesAt k (Event.path k x) 0 (z x i) (a i))) ≤
      (1/2048)^S.card * initialRate topHist 8 (Event.width k) (n-S.card) 0 1 := by
  apply tightAverage k S (fun x i => matchesAt k (Event.path k x) 0 (z x i))
  intro x i hi
  obtain ⟨l,u,h⟩ := legal x i hi
  exact firstMarker k x (z x i) l u h
#print axioms tightMarkers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
