import Uniform2754SmallDueGate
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
namespace Early

abbrev Trace8 (H : Type) := Finset H → ℕ → ℚ

def groupMass (g : H → Status) (u k : ℕ) (m : Mask) (V : Trace8 H) :=
  ∑ r ∈ Wide.available u 8 g, finalMass g u 8 m r *
    (if activations g r < k then V (entered g r) (live (moved 8 g r)).card else 0)

def groupPrice (g : H → Status) (u k : ℕ) (m : Mask) (V : Trace8 H) :=
  ∑ S ∈ (eligible 8 (shape g)).powerset, charge g u 8 S *
    (if S.card < k then max 0 (evalPowers u 8 m 1 (live g).card S.card
      (S ∩ layer 8 2 (shape g)).card (V S)) else 0)

theorem groupBound (h : Paired.History2754Arrival.domain 8 g) (m : Mask) (u k : ℕ)
    (V : Trace8 H) (pos : ∀ S j,0 ≤ V S j) :
    groupMass g u k m V ≤ groupPrice g u k m V := by
  have mem : ∀ r ∈ Wide.available u 8 g, entered g r ∈ (univ : Finset (Finset H)) :=
    fun _ _ => mem_univ _
  unfold groupMass groupPrice
  rw [←sum_fiberwise_of_maps_to mem]
  conv_rhs => rw [show (eligible 8 (shape g)).powerset =
    univ.filter (fun S => S ⊆ eligible 8 (shape g)) by ext; simp,sum_filter]
  refine sum_le_sum fun S _ => ?_
  by_cases sub : S ⊆ eligible 8 (shape g)
  · rw [if_pos sub]
    by_cases small : S.card < k
    · rw [if_pos small]
      have nn : 0 ≤ charge g u 8 S :=
        prod_nonneg fun _ _ => mul_nonneg (by norm_num) (Status.ratePos ..)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) nn)
      have eq := powersEval u 8 m S sub 1 (V S)
      rw [(same g (fun _ => .dark) u).2.1] at eq
      simp only [show (8:Fin 11).val=8 by rfl] at eq
      rw [←eq,lineSum,mul_sum,sum_filter]
      simp only [show (8:Fin 11).val=8 by rfl,(same g (fun _ => .dark) u).2.2.1]
      refine sum_le_sum fun z hz => ?_
      obtain ⟨entry,_,_,after,fee⟩ := same g z u
      rw [cut]
      simp only [show (8:Fin 11).val=8 by rfl]
      rw [gateEq sub,entry,after,fee]
      by_cases e : entered g z=S
      case neg => simp [Masks.ind,e]
      rw [if_pos e]
      have transfer :
          Masks.ind (entered g z = S ∧ allowed (shape g) 8 z) * tariff g z 1 *
            History2754.coeff 8 (Choice.plain ∘ z) m =
            (if allowed (shape g) 8 z then tariff g z 1 * History2754.coeff 8 (Choice.plain ∘ z) m else 0) := by
        by_cases h1 : allowed (shape g) 8 z <;> simp [Masks.ind,e,h1]
      rw [transfer]
      have a : activations g z=S.card := congrArg Finset.card e
      rw [a,if_pos small,e,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by rw [←e];exact upper h m u z) (pos ..)
    rw [if_neg small,mul_zero]
    refine le_of_eq (sum_eq_zero fun z hz => ?_)
    have a : activations g z=S.card := congrArg Finset.card (show entered g z=S from (mem_filter.mp hz).2)
    rw [a,if_neg small,mul_zero]
  rw [if_neg sub]
  refine le_of_eq (sum_eq_zero fun z hz => ?_)
  have off : finalMass g u 8 m z=0 := by
    by_contra ok
    exact sub (by rw [←(mem_filter.mp hz).2,←(same g z u).1];exact member (permits ok))
  rw [off,zero_mul]
#print axioms groupBound
end Early
end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
