import Uniform2754OrdinaryHistoryProbePickBandsMarkedRates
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


abbrev Trace := ℕ → ℕ → ℕ → ℕ → ℕ → ℚ

def taggedRoll (g : H → Status) (u k : ℕ) (b : Fin 11) (m : Mask) (V : Trace) :=
  ∑ r ∈ Wide.available u b.val g,transition g u b m r *
    (if activations g r < k then
      V (live (moved b.val g r)).card (activations g r) (late b.val g r)
        (hits b.val g r) (sent r)
    else 0)

def byCount (g : H → Status) (u b : ℕ) (f : ℕ → ℕ → ℕ → ℚ) :=
  ∑ S ∈ (eligible b g).powerset,charge g u b S *
    f S.card (S ∩ layer b 2 g).card (S ∩ marks b 2 g).card

def mixedPrice (u k : ℕ) (b : Fin 11) (m : Mask) (live : ℕ)
    (V : Trace) (n t c : ℕ) :=
  if n<k then max 0 (pairedMixed u b m live n t (fun j z => V j n t c z)) else 0

theorem byMarks (b : Fin 11) (h : Well b.val g) (m : Mask) (u k : ℕ)
    (V : Trace) (pos : ∀ j n t c z,0 ≤ V j n t c z) :
    taggedRoll g u k b m V ≤ byCount g u b.val (mixedPrice u k b m (live g).card V) := by
  have mem : ∀ r ∈ Wide.available u b.val g, entered g r ∈ (univ : Finset (Finset H)) :=
    fun _ _ => mem_univ _
  unfold taggedRoll byCount
  rw [←sum_fiberwise_of_maps_to mem]
  conv_rhs =>
    rw [show (eligible b.val g).powerset = univ.filter (fun S => S ⊆ eligible b.val g) by ext; simp,sum_filter]
  refine sum_le_sum fun S _ => ?_
  by_cases sub : S ⊆ eligible b.val g
  · rw [if_pos sub,mixedPrice]
    by_cases small : S.card < k
    · rw [if_pos small]
      have nn : 0 ≤ charge g u b.val S :=
        prod_nonneg fun _ _ => mul_nonneg (by norm_num) (Status.ratePos ..)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) nn)
      rw [←markSliceEq u b m S sub,markSlice,mul_sum]
      refine sum_le_sum fun r hr => ?_
      have e : entered g r=S := (mem_filter.mp hr).2
      have a : activations g r=S.card := congrArg Finset.card e
      rw [a,if_pos small,late,hits,e,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by rw [←e];exact upper b h m u r) (pos ..)
    rw [if_neg small,mul_zero]
    refine le_of_eq (sum_eq_zero fun r hr => ?_)
    have a : activations g r=S.card := congrArg Finset.card (show entered g r=S from (mem_filter.mp hr).2)
    rw [a,if_neg small,mul_zero]
  rw [if_neg sub]
  refine le_of_eq (sum_eq_zero fun r hr => ?_)
  have off : transition g u b m r=0 := by
    by_contra ok
    exact sub (by rw [←(mem_filter.mp hr).2];exact member (validRow b h m ok))
  rw [off,zero_mul]

#print axioms byMarks
end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
