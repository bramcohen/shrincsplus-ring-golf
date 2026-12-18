import Uniform2754OrdinaryHistoryProbeSignedSafe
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

theorem monoOrdered (dark : hit d=∅) (L : List (X → ℚ)) (g : Ready hit d 1 L) : Antitone (eval hit L) := by
  intro T S sub
  have low (q : B) (U : Finset B) : eval hit L (insert q U) ≤ eval hit L U := by
    rw [←sub_nonneg,dropTest]
    exact safe hit d dark _ _ le_rfl (Ready.cutAll hit d g q) _
  have aux (U : Finset B) : eval hit L (U ∪ T) ≤ eval hit L T := by
    induction U using Finset.induction_on with
    | empty => simp
    | insert q U _ ih =>
      rw [insert_union]
      exact (low q _).trans ih
  simpa [union_eq_left.mpr sub] using aux S

theorem raiseOrdered (dark : hit d=∅) (L : List (X → ℚ)) (g : Ready hit d 1 L) {p q : X → ℚ} (e : Lift d p q) (S : Finset B) :
    eval hit (p::L) S ≤ eval hit (q::L) S := by
  have eq (r : X → ℚ) : eval hit (r::L) S =
      (∑ x,r x) * eval hit L S + ∑ x,r x * (eval hit L (S \ hit x) - eval hit L S) := by
    simp_rw [eval,mul_sub,sum_sub_distrib,←sum_mul]
    ring
  rw [eq p,eq q]
  apply add_le_add (mul_le_mul_of_nonneg_right e.2.1
    (safe hit d dark _ L le_rfl (Ready.lower hit d (by decide : 0 ≤ 1) g) S))
  apply sum_le_sum
  intro x _
  by_cases h : x=d
  · simp [h,dark]
  exact mul_le_mul_of_nonneg_right (e.2.2 x h)
    (sub_nonneg.mpr (monoOrdered hit d dark L g (sdiff_subset)))


theorem ordered (dark : hit d=∅) {L K : List (X → ℚ)}
    (e : List.Forall₂ (Lift d) L K) (g : Ready hit d 1 K) (S : Finset B) :
    eval hit L S ≤ eval hit K S := by
  induction e generalizing S with
  | nil => exact le_rfl
  | @cons p q L K a _ ih =>
    refine le_trans (b:=eval hit (p::K) S) ?_ (raiseOrdered hit d dark K g.2 a S)
    rw [eval,eval]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ih g.2 _) (a.1 x)

theorem special (dark : hit d=∅) {L K : List (X → ℚ)}
    (e : List.Forall₂ (Lift d) L K) (g : Ready hit d 1 K)
    {p q : X → ℚ} (ex : Lift d p q) (S : Finset B) :
    eval hit (p::L) S ≤ eval hit (q::K) S := by
  refine le_trans (b:=eval hit (p::K) S) ?_ (raiseOrdered hit d dark K g ex S)
  rw [eval,eval]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ordered hit d dark e g _) (ex.1 x)

#print axioms special
end Signed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
