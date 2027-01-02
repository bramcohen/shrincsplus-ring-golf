import HeavyGuardColumns2752
import Alias29ContactsSigned

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace GuardPower
open Words

open _root_.Short2755.Primary.RootGame.Alias29
open Contacts PhysicalRanks

open FastPairs

def bits : Words.Mask ≃ Contacts.Masks.Mask where
  toFun I i := decide (i ∈ I)
  invFun m := univ.filter fun i => m i = true
  left_inv I := by ext i; simp
  right_inv m := by funext i; simp

theorem bits_get (I : Words.Mask) (i : Fin 4) : bits I i = true ↔ i ∈ I :=
  decide_eq_true_iff

theorem sign_eq (I : Words.Mask) : Contacts.Masks.sign (bits I) = (-1:ℚ)^I.card := by
  simp only [Contacts.Masks.sign,Contacts.Masks.pick,bits_get,← prod_filter,
    filter_mem_eq_inter,univ_inter,prod_const]

theorem quiet_eq (I : Words.Mask) (y : Column) (d : Site) :
    (∑ j : Column, if ∀ i ∈ I, ¬ Contacts.Masks.supplies (realize d j) (realize 0 y) i
      then 1 else 0) = centerAt y (bits I) d := by
  rw [← fourCount]
  simp only [Contacts.Masks.avoids,bits_get]

theorem inner_eq (I : Words.Mask) (y : Column) :
    (avoid (inner y) I).card = centerAt y (bits I) 0 := by
  rw [avoid,card_eq_sum_ones,sum_filter]
  exact quiet_eq I y 0

theorem outer_eq (I : Words.Mask) (y : Column) :
    (avoid (outer y) I).card = offAt y (bits I) := by
  rw [avoid,card_eq_sum_ones,sum_filter,Fintype.sum_prod_type]
  simp only [outer,quiet_eq]
  unfold offAt
  rw [sumSides]
  exact sum_coe_sort shifts (fun d => centerAt y (bits I) d)

#print axioms bits_get
#print axioms sign_eq
#print axioms quiet_eq
#print axioms inner_eq
#print axioms outer_eq
end GuardPower
end
end Uniform2752.Heavy.Middle
