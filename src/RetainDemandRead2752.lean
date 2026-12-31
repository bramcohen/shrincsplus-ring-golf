import RetainDemandRows2752

namespace RetainDemand2752
open WarmChain2752 (Slot)
open WarmAction2752 (Plan)
open RetainWarmLink2752 (input)
set_option autoImplicit false
set_option maxHeartbeats 1600000

abbrev Hint := Slot → Plan

def frontRead (hint : Nat → Hint) (D r q z b m : Nat) (big : Bool) (d : Fin 4) (n i : Nat) :=
  RetainShiftPack2752.group r q z b m big d D (fun t => book D (hint t)) n i

def rearRead (hint : Hint) (D q z l m : Nat) (big : Bool) (n s i : Nat) :=
  WarmRead2752.entry (WarmRear2752.box D)
    (WarmSource2752.rightWord (input q z big) D (book D hint) m l) n s i

def fourRead (hint : Fin 4 → Plan) (D q z l m : Nat) (big : Bool) (n s i : Nat) :=
  let p := plans D q z (RetainShiftPack2752.actual q l m) hint
  WarmRead2752.entry (RetainShiftPack2752.box D)
    (RetainShiftPack2752.rearWord q z l m D big p) n s i

theorem frontRead_eq (hint : Nat → Hint) (D r q z b m : Nat) (big : Bool)
    (d : Fin 4) (n i : Nat) (hq : q ≤ 28) (hd : D ≤ 31) (hn : n ≤ D) (hi : i ≤ n) :
    frontRead hint D r q z b m big d n i =
      RetainFrontFields2752.block r q z d b m big n i :=
  RetainShiftPack2752.group_eq hq (fun t _ => front hq hd (r+t) z m (q-b) big d (hint t)) n i hn hi

theorem rearRead_eq (hint : Hint) (D q z l m : Nat) (big : Bool)
    (n s i : Nat) (hq : q ≤ 28) (hd : D ≤ 31) (hm : m < 16)
    (hn : n ≤ D) (hs : s ≤ n) (hi : i ≤ n) :
    rearRead hint D q z l m big n s i = RetainRearFields2752.rows q z 2 l m big n s i := by
  rw [rearRead, WarmSource2752.right_eq (x := input q z big) hq
    (rear hq hd z m l big hint) n s i hn hs hi, RetainWarmLink2752.right_eq _ _ _ _ _ hm]

theorem fourRead_eq (hint : Fin 4 → Plan) (D q z l m : Nat) (big : Bool)
    (n s i : Nat) (hq : q ≤ 28) (hd : D ≤ 31)
    (hn : n ≤ D) (hs : s ≤ n) (hi : i ≤ n) :
    fourRead hint D q z l m big n s i = RetainRearFields2752.rows q z 4 l m big n s i :=
  RetainShiftPack2752.rear_eq hq (four hd q z m l big hint) n s i hn hs hi

end RetainDemand2752
