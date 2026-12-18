import Uniform2754OrdinaryHistoryProbeSignedPos
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Signed
variable {X B : Type} [Fintype X] [DecidableEq B]
variable (hit : X → Finset B) (d : X)

theorem mono (dark : hit d=∅) (L : List (X → ℚ)) {n : ℕ} (len : L.length ≤ n)
    (g : ∀ p ∈ L,Good hit d (n+1) p) : Antitone (eval hit L) := by
  intro T S sub
  have low (q : B) (U : Finset B) : eval hit L (insert q U) ≤ eval hit L U := by
    rw [←sub_nonneg,dropTest]
    apply positive hit d dark n _ (by simpa using len)
    intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact (g r hr).restrict hit d q
  have aux (U : Finset B) : eval hit L (U ∪ T) ≤ eval hit L T := by
    induction U using Finset.induction_on with
    | empty => simp
    | insert q U _ ih =>
      rw [insert_union]
      exact (low q _).trans ih
  simpa [union_eq_left.mpr sub] using aux S

def Lift (p q : X → ℚ) :=
  (∀ x,0 ≤ p x) ∧ (∑ x,p x) ≤ ∑ x,q x ∧ ∀ x,x ≠ d → p x ≤ q x

theorem raise (dark : hit d=∅) (L : List (X → ℚ)) {n : ℕ} (len : L.length ≤ n)
    (g : ∀ p ∈ L,Good hit d (n+1) p) {p q : X → ℚ} (e : Lift d p q) (S : Finset B) :
    eval hit (p::L) S ≤ eval hit (q::L) S := by
  have eq (r : X → ℚ) : eval hit (r::L) S =
      (∑ x,r x) * eval hit L S + ∑ x,r x * (eval hit L (S \ hit x) - eval hit L S) := by
    simp_rw [eval,mul_sub,sum_sub_distrib,←sum_mul]
    ring
  rw [eq p,eq q]
  apply add_le_add (mul_le_mul_of_nonneg_right e.2.1
    (positive hit d dark n L len (fun i hi => (g i hi).weaken hit d (by omega)) S))
  apply sum_le_sum
  intro x _
  by_cases h : x=d
  · simp [h,dark]
  exact mul_le_mul_of_nonneg_right (e.2.2 x h)
    (sub_nonneg.mpr (mono hit d dark L len g (sdiff_subset)))

theorem replaceAll (dark : hit d=∅) {n : ℕ} {L K : List (X → ℚ)}
    (e : List.Forall₂ (Lift d) L K) (len : K.length ≤ n)
    (g : ∀ p ∈ K,Good hit d n p) (S : Finset B) :
    eval hit L S ≤ eval hit K S := by
  induction e generalizing S with
  | nil => exact le_rfl
  | @cons p q L K a _ ih =>
    rw [List.length_cons] at len
    have h : ∀ r ∈ K,Good hit d n r := fun r hr => g r (by simp [hr])
    refine le_trans (b:=eval hit (p::K) S) ?_ (raise hit d dark K le_rfl
      (fun r hr => (h r hr).weaken hit d len) a S)
    rw [eval,eval]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ih (by omega) h _) (a.1 x)

#print axioms replaceAll
end Signed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
