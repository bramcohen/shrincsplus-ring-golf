import Uniform2754OrdinaryHistoryProbePickBandsFinalMass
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


abbrev FinishTrace := ℕ → ℕ → ℕ → ℕ → ℚ

def finishRoll (g : H → Status) (u k : ℕ) (b : Fin 11) (m : Mask) (V : FinishTrace) :=
  ∑ r ∈ Wide.available u b.val g,finalMass g u b m r *
    (if activations g r < k then
      V (live (moved b.val g r)).card (activations g r) (late b.val g r)
        (hits b.val g r)
    else 0)

def finishPrice (u k : ℕ) (b : Fin 11) (m : Mask) (live : ℕ)
    (V : FinishTrace) (n t c : ℕ) :=
  if n<k then max 0 (evalPowers u b m 1 live n t (fun j => V j n t c)) else 0

theorem byFinish (b : Fin 11) (h : Well b.val g) (m : Mask) (u k : ℕ)
    (V : FinishTrace) (pos : ∀ j n t c,0 ≤ V j n t c) :
    finishRoll g u k b m V ≤ byCount g u b.val (finishPrice u k b m (live g).card V) := by
  have mem : ∀ r ∈ Wide.available u b.val g, entered g r ∈ (univ : Finset (Finset H)) :=
    fun _ _ => mem_univ _
  unfold finishRoll byCount
  rw [←sum_fiberwise_of_maps_to mem]
  conv_rhs =>
    rw [show (eligible b.val g).powerset = univ.filter (fun S => S ⊆ eligible b.val g) by ext; simp,sum_filter]
  refine sum_le_sum fun S _ => ?_
  by_cases sub : S ⊆ eligible b.val g
  · rw [if_pos sub,finishPrice]
    by_cases small : S.card < k
    · rw [if_pos small]
      have nn : 0 ≤ charge g u b.val S :=
        prod_nonneg fun _ _ => mul_nonneg (by norm_num) (Status.ratePos ..)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) nn)
      rw [←powersEval u b m S sub,lineSum,mul_sum,sum_filter]
      refine sum_le_sum fun r hr => ?_
      rw [cut,gateEq sub]
      by_cases e : entered g r=S
      case neg => simp [Masks.ind,e]
      rw [if_pos e]
      have transfer :
          Masks.ind (entered g r = S ∧ allowed g b.val r) * tariff g r 1 *
            History2754.coeff b (Choice.plain ∘ r) m =
            (if allowed g b.val r then tariff g r 1 * History2754.coeff b (Choice.plain ∘ r) m else 0) := by
        by_cases h1 : allowed g b.val r <;> simp [Masks.ind,e,h1]
      rw [transfer]
      have a : activations g r=S.card := congrArg Finset.card e
      rw [a,if_pos small,late,hits,e,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by rw [←e];exact finalUpper b h m u r) (pos ..)
    rw [if_neg small,mul_zero]
    refine le_of_eq (sum_eq_zero fun r hr => ?_)
    have a : activations g r=S.card := congrArg Finset.card (show entered g r=S from (mem_filter.mp hr).2)
    rw [a,if_neg small,mul_zero]
  rw [if_neg sub]
  refine le_of_eq (sum_eq_zero fun r hr => ?_)
  have off : finalMass g u b m r=0 := by
    by_contra ok
    exact sub (by rw [←(mem_filter.mp hr).2];exact member (validRow b h m (onRow b h m ok)))
  rw [off,zero_mul]

def finishEstimate (u k n : ℕ) (b : Fin 11) (m : Mask) (s : Marked) (V : FinishTrace) :=
  planned s (n-s.base.size) (max 1 (4096*startRate u b.val)) (finishPrice u k b m s.base.lit V)

theorem finishBound (hu : Width u) (b : Fin 11) (h : Well b.val g) (m : Mask) (k : ℕ)
    (V : FinishTrace) (pos : ∀ j n t c,0 ≤ V j n t c) :
    finishRoll g u k b m V ≤ finishEstimate u k (Fintype.card H) b m (detail b.val g) V := by
  have eq : Fintype.card H - (detail b.val g).base.size = (old g b.val).card := by
    change Fintype.card H - (state b.val g).size = _
    have := countTotal g b.val
    omega
  rw [finishEstimate,eq]
  refine (byFinish b h m u k V pos).trans (plannedBound hu h (le_max_left ..) (le_max_right ..) _ ?_)
  intro n t c
  unfold finishPrice
  split
  · exact le_max_left ..
  exact le_rfl


#print axioms finishBound
end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
