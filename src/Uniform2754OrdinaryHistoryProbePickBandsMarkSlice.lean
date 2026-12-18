import Uniform2754OrdinaryHistoryProbePickBandsDetail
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

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def pairedMixed (u : ℕ) (b : Fin 11) (m : Mask)
    (k total t : ℕ) (F : ℕ → ℕ → ℚ) :=
  evalPowers u b m 0 k total t (fun j => F j 0) +
    (evalPowers u b m 2 k total t (fun j => F j 1) -
      evalPowers u b m 0 k total t (fun j => F j 1))/2

def markSlice (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask) (S : Finset H)
    (F : ℕ → ℕ → ℚ) :=
  ∑ r ∈ (Wide.available u b.val g).filter (fun r => entered g r = S),
    whenPaid g u b m r * F (live (moved b.val g r)).card (sent r)

theorem tariffZero (g : H → Status) (r : H → Run)
    (h : Paired.has (Choice.plain ∘ r) 2) : tariff g r 0 = 0 := by
  obtain ⟨j,e⟩ := h
  have flag : (r j).wide=true := by
    simp only [Function.comp_apply,Choice.radius] at e
    split at e
    · assumption
    contradiction
  exact prod_eq_zero (mem_univ j) (by rw [if_pos flag,mul_zero])

theorem tariffBoth (g : H → Status) (r : H → Run)
    (h : ¬ Paired.has (Choice.plain ∘ r) 2) : tariff g r 0 = tariff g r 2 := by
  refine prod_congr rfl fun j _ => ?_
  have no : ¬ (r j).wide=true := fun e =>
    h ⟨j,by simp only [Function.comp_apply,Choice.radius,if_pos e]⟩
  rw [if_neg no,if_neg no]

theorem markSliceEq (u : ℕ) (b : Fin 11) (m : Mask)
    (S : Finset H) (sub : S ⊆ eligible b.val g) (F : ℕ → ℕ → ℚ) :
    markSlice g u b m S F =
      pairedMixed u b m (live g).card S.card (S ∩ layer b.val 2 g).card F := by
  unfold pairedMixed
  simp_rw [←powersEval u b m S sub,lineSum]
  rw [←sum_sub_distrib,sum_div,←sum_add_distrib,markSlice,sum_filter]
  refine sum_congr rfl fun r _ => ?_
  rw [cut,gateEq sub,whenPaid,unitTransition,sent]
  by_cases e : entered g r = S
  · by_cases v : allowed g b.val r
    · simp only [Masks.ind,e,v,and_self,if_true]
      split
      · rw [tariffZero g r ‹_›]
        ring
      rw [tariffBoth g r ‹_›]
      ring
    simp [Masks.ind,e,v]
  simp [Masks.ind,e]

#print axioms markSliceEq
end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
