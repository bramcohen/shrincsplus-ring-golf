import Uniform2752RetainedFrontMain

namespace Uniform2752FrontTotal
open Uniform2752RetainedFrontMain
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveBinsRef
open Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveUpperRef
open Uniform2752InteriorBandSievePacked Uniform2752RetainedFrontWalk
set_option autoImplicit false

noncomputable def roundedAt (r i t : Nat) :=
  termP i (partialW 320 29 r caps29 i) (t / 21) (t % 21)
noncomputable def finalWord (r : Nat) :=
  ((List.range 30).map fun i => packR 320 (roundedAt r i) 168).sum

theorem term_room (i P h col : Nat) : termP i P h col < 2^314 := by
  unfold termP
  split
  · have hx : fieldAt 320 P (21 * (h - min i CUT) + col) < 2^320 :=
      Nat.mod_lt _ (by decide)
    have hd : 91 ≤ FAR * NEAR * T ^ i := by
      exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < T))
    unfold ceildiv
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    have bound := Nat.mul_le_mul_left (2^314 - 1) hd
    rw [Nat.sub_mul, Nat.one_mul] at bound
    omega
  · decide

theorem total_room (r t : Nat) :
    ((List.range 30).map fun i => roundedAt r i t).sum < 2^320 := by
  have bound (L : List Nat) :
      (L.map fun i => roundedAt r i t).sum ≤ L.length * 2^314 := by
    induction L with
    | nil => exact Nat.zero_le _
    | cons i L ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add ih (Nat.le_of_lt (term_room _ _ _ _))
  exact Nat.lt_of_le_of_lt (bound (List.range 30)) (by rw [List.length_range]; decide)

theorem main_total (r : Nat)
    (safe : ∀ i < 30, partialW 0 29 r caps29 i < 2^320)
    (h c : Nat) (hh : h < 8) (hc : c < 21) :
    mainH 29 r caps29 h c = fieldAt 320 (finalWord r) (21*h+c) := by
  rw [finalWord, packR_sum 320 168 (roundedAt r),
    field 168 320 _ (fun t _ => total_room r t) _ (by omega)]
  unfold mainH
  rw [show 1 + min 29 33 = 30 by decide]
  refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
  have hi := List.mem_range.mp hi
  rw [roundedAt, show (21*h+c)/21 = h by omega, show (21*h+c)%21 = c by omega, termP]
  by_cases hm : min i CUT ≤ h
  · rw [if_pos hm, if_pos hm]
    have ht : 21 * (h - min i CUT) + c < 168 := by omega
    rw [partial_field 320 29 r caps29 i (by omega) (safe i hi) _ ht,
      show (21 * (h - min i CUT) + c) / 21 = h - min i CUT by omega,
      show (21 * (h - min i CUT) + c) % 21 = c by omega]
  · rw [if_neg hm, if_neg hm]

#print axioms term_room
#print axioms total_room
#print axioms main_total

end Uniform2752FrontTotal
