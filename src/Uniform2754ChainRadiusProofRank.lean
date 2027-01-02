import Uniform2754ChainRadiusProofForward
import Uniform2754OrdinaryHistoryProbePickBandsFinalMass
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

theorem realize {I : Type} [DecidableEq I] {w : I → ℚ} {z : I → Summary8}
    {freq : Code → ℕ} {cs : List Code} {x : Summary8} {S : Finset I}
    (hx : Reached freq cs x) (hs : Split w z S (cs.map fun c => (freq c, unpack c))) :
    ∃ U ⊆ S, (∑ i ∈ U, z i) = x := by
  induction hx generalizing S with
  | zero => exact ⟨∅,empty_subset _,sum_empty⟩
  | @add cs c x k ok tail ih =>
    simp only [List.map_cons,unpack] at hs
    generalize he : (freq c,(c.1:ℚ),feature c,feature c) ::
        cs.map (fun a => (freq a,(a.1:ℚ),feature a,feature a)) = bs at hs
    cases hs with
    | empty => contradiction
    | @more A B p v bs dis eq rest =>
      obtain ⟨head,restEq⟩ := List.cons.inj he
      obtain ⟨sz,snd⟩ := Prod.mk.inj head
      obtain ⟨_,e⟩ := Prod.mk.inj snd
      have bound : k ≤ A.card := by rw [← sz];exact Nat.le_of_lt_succ (mem_range.mp ok)
      obtain ⟨a,sub,card⟩ := Finset.exists_subset_card_eq bound
      rw [←restEq] at rest
      obtain ⟨b,subb,sum⟩ := ih rest
      refine ⟨a ∪ b,union_subset_union sub subb,?_⟩
      rw [sum_union (dis.mono sub subb),sum]
      congr 1
      rw [e,←card,←sum_const]
      exact sum_congr rfl fun i hi => (eq i (sub hi)).2

#print axioms realize
end Duty
end

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

def rankPrice (u : ℕ) (v : Mask) (k total young j : ℕ) :=
  evalPowers u 8 v 1 k total young (fun i => if i=j then 1 else 0)

theorem expandRanks (u : ℕ) (v : Mask) (S : Finset (Fin n))
    (h : S ⊆ Cohorts.eligible 8 g) (F : ℕ → ℚ) :
    evalPowers u 8 v 1 (Cohorts.live g).card S.card (S ∩ layer (8 : Fin 11).val 2 g).card F =
    ∑ j ∈ range (n+1),rankPrice u v (Cohorts.live g).card S.card (S ∩ layer (8 : Fin 11).val 2 g).card j * F j := by
  unfold rankPrice
  simp_rw [←powersEval u 8 v S h,lineSum,sum_mul]
  rw [sum_comm (s:=range (n+1))]
  refine sum_congr rfl fun z _ => ?_
  have bound : (Cohorts.live (Cohorts.moved 8 g z)).card < n+1 :=
    Nat.lt_succ_of_le (by simpa using card_le_univ (Cohorts.live (Cohorts.moved 8 g z)))
  simp [mul_ite,ite_mul, bound]

theorem rankNN (u : ℕ) (v : Mask) (S : Finset (Fin n))
    (h : S ⊆ Cohorts.eligible 8 g) (j : ℕ) :
    0 ≤ rankPrice u v (Cohorts.live g).card S.card (S ∩ layer (8 : Fin 11).val 2 g).card j := by
  rw [rankPrice,←powersEval u 8 v S h,lineSum]
  apply sum_nonneg
  intro z _
  refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) (coeffNN ..)) ?_
  · unfold Cohorts.cut Masks.ind
    split <;> norm_num
  · apply prod_nonneg
    intro i _
    unfold Cohorts.unitFee
    split_ifs <;> positivity
  · split <;> norm_num

#print axioms expandRanks
#print axioms rankNN
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
