import Uniform2754OrdinaryHistoryProbePickCompile
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

def accepts (p q : Wide.History2754.Plan H) := subplan q (attach p q)

def account (p : Wide.History2754.Plan H) (f : Gain H) : Gain H :=
  fun q => if accepts p q then f (attach p q) else 0

omit [DecidableEq H] in
theorem jointEval (A B : Bundle H) (f : Gain H) :
    evaluate (join A B) f = evaluate A (fun p => evaluate B (account p f)) := by
  let P := A.choices ×ˢ B.choices
  change (∑ e ∈ ((P.filter agree).image unionOf).image (pool (P.filter agree)),e.2*f e.1) = _
  rw [Wide.History2754.aggregate,sum_filter]
  unfold P
  rw [sum_product]
  unfold evaluate
  simp only [payOf,mul_sum,mul_assoc]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  unfold account
  by_cases h : agree (u,v)
  · rw [if_pos h,if_pos (show accepts u.1 v.1 from h)]
    rfl
  rw [if_neg h,if_neg (show ¬accepts u.1 v.1 from h),mul_zero,mul_zero]

def respects (A : Chart) (T : Finset Wide.Ticket) := ∀ i,A.menu i ⊆ T

theorem separatePay {A B : Chart} {X Y : Finset Wide.Ticket} (a : respects A X)
    (b : respects B Y) (sep : Disjoint X Y) (v : A.D ↪ H) (u : B.D ↪ H)
    (x : A.D → Wide.Ticket) (y : B.D → Wide.Ticket)
    (hx : x ∈ Fintype.piFinset A.menu) (hy : y ∈ Fintype.piFinset B.menu) :
    accepts (writeAt v x) (writeAt u y) ↔ Disjoint (univ.image u) (univ.image v) := by
  constructor
  · intro h
    apply disjoint_left.mpr
    intro i hu hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    obtain ⟨k,_,e⟩ := mem_image.mp hv
    have t := h _ _ (own u y j)
    rw [attach,←e,own] at t
    have r : x k=y j := Option.some.inj t
    exact disjoint_left.mp sep (a _ (Fintype.mem_piFinset.mp hx k))
      (by rw [r];exact b _ (Fintype.mem_piFinset.mp hy j))
  intro d i t ht
  have hu : i ∈ univ.image u := by
    by_contra e
    rw [remote _ _ _ e] at ht
    contradiction
  rw [attach,remote v x i (disjoint_left.mp d hu)]
  exact ht

#print axioms jointEval
#print axioms separatePay
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
