import Alias29ContactsPairRankSeats
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 10700

variable (u b : ℕ) (v : Bool) (t : Quad) (R : ℕ)
def forceDigit (i : Fin 4) := if i.val<starts u b then 0 else
  128*radix b * (16*radix b+slotDigits b v t R i)

theorem seatDigitsEq (h : ∀ i,t i≤cap b+1) (m : Mask) (i : Fin 4) :
    (∑ x, seat u b m v t R i x) = if i∈m then forceDigit u b v t R i else 2 := by
  by_cases a : i∈m
  · by_cases e : i.val<starts u b
    · simp [forceDigit,seat,booth,offers,a,e,Fintype.prod_bool]
    have y : 0<4*b+i.val := by
      have := i.isLt
      unfold starts at e
      split_ifs at e <;> omega
    let F := sliceNum b .pending (some (side i)) v t R
    have z (x : Bool) (o : Bool) :
        booth u b (stencil b (fun _ => x)) .pending (some (side i)) v t R (some (i,o)) =
        ((Choice.reserved i.val o x).map F).sum := by
      simp [booth,offers,Status.live,e,stencil,y,F]
    have r (x : Bool) : ((Choice.reserved i.val true x).map F).sum = 128*radix b := by
      simp only [Choice.reserved,if_true,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,
        F,silentPrice b v t R _ _ _ h]
      simp;ring
    simp only [seat,a,if_true,Fintype.prod_bool,z,r,←mul_sum,reservedSum,forceDigit,if_neg e,
      slotDigits]
    unfold F
    rw [silentPrice b v t R i false false h]
    rfl
  simp [seat,a]
#print axioms seatDigitsEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
