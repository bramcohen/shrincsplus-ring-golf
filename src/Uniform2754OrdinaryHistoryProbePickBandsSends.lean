import Uniform2754OrdinaryHistoryProbePickBandsJoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

def paidSend (g : H → Status) (u b : ℕ) (r : H → Run) (n : ℚ) :=
  ∏ j,(Wide.fee u b (g j) (r j) * if (r j).wide then n else 1)

theorem fullSend (g : H → Status) (u b : ℕ) (r : H → Run) :
    paidSend g u b r 2 = ∏ j,Paired.cost (g j) u b false (.plain (r j)) := by
  unfold paidSend
  refine prod_congr rfl fun j _ => ?_
  cases r j <;> norm_num [Wide.fee,Paired.cost,Choice.radius,Choice.shape,Run.wide,prepaid]
  split <;> first | contradiction | rfl

theorem sends (g : H → Status) (u b : ℕ) (r : H → Run) :
    (∏ j,Paired.cost (g j) u b (defer (Choice.plain ∘ r) j) (.plain (r j))) =
      (paidSend g u b r 0 + paidSend g u b r 2)/2 := by
  let a := Choice.plain ∘ r
  have no (j : H) : (a j).radius ≠ 4 := by
    simp only [a,Function.comp_apply,Choice.radius]
    split <;> decide
  have eq := productCoupon a g u b (fun j _ e _ => (no j e.1).elim)
  have zero : ¬ Paired.has a 4 := fun ⟨j,h⟩ => no j h
  rw [fullSend]
  unfold couponFactor at eq
  rw [if_neg zero,mul_one] at eq
  change (∏ j,Paired.cost (g j) u b (defer a j) (a j)) =
    (paidSend g u b r 0 + ∏ j,Paired.cost (g j) u b false (a j))/2
  by_cases e : Paired.has a 2
  · rw [if_pos e] at eq
    obtain ⟨j,hj⟩ := e
    have h : (r j).wide = true := by
      simp only [a,Function.comp_apply,Choice.radius] at hj
      split at hj
      · assumption
      contradiction
    have f : paidSend g u b r 0 = 0 :=
      prod_eq_zero (mem_univ j) (by rw [if_pos h,mul_zero])
    rw [f]
    norm_num at eq
    linarith
  rw [if_neg e,mul_one] at eq
  have f : paidSend g u b r 0 = paidSend g u b r 2 := by
    unfold paidSend
    refine prod_congr rfl fun j _ => ?_
    have off : ¬ (r j).wide=true := fun w =>
      e ⟨j,by simp only [a,Function.comp_apply,Choice.radius,if_pos w]⟩
    rw [if_neg off,if_neg off]
  rw [f,fullSend,eq]
  change (∏ j,Paired.cost (g j) u b false (a j)) = ((∏ j,Paired.cost (g j) u b false (a j)) + ∏ j,Paired.cost (g j) u b false (a j))/2
  ring

#print axioms sends
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
