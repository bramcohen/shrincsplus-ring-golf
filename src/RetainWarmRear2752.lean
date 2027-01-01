import RetainWarmMenus2752

namespace RetainWarmLink2752
open WarmChain2752 (stack fees out_zero)
open WarmSource2752 (isolated backRoot pad right back)
open RetainRearFields2752 (count positions)
set_option autoImplicit false
set_option maxHeartbeats 1800000

def reduced : List (Fin 4) → Bool
  | [i] => decide (2 ≤ i.val)
  | _ => false

theorem count_eq (q l v : Nat) (hv : v < 16) :
    (if isolated v then l else q) = count q l (positions v) := by
  have check : (List.range 16).all (fun u => isolated u == reduced (positions u)) = true := by
    decide +kernel
  have e : isolated v = reduced (positions v) :=
    eq_of_beq (List.all_eq_true.mp check v (List.mem_range.mpr hv))
  rw [e]
  cases positions v with
  | nil => rfl
  | cons i ds =>
    cases ds with
    | nil => simp [count, reduced]
    | cons => rfl

def rslot (q z v l : Nat) (big : Bool) (i : Fin 4) :=
  let x := input q z big
  WarmRear2752.item (pad x 104) x.policy (backRoot x v l) (8+i.val)

theorem rear_fold (q z v l : Nat) (big : Bool) (ds : List (Fin 4)) :
    stack (ds.map (rslot q z v l big)) =
      RetainRearFields2752.fold q z 2 (if isolated v then l else q) big
        (ds.filter fun i => v.testBit i.val) := by
  induction ds with
  | nil => rfl
  | cons i ds ih =>
    rw [List.map_cons, stack, ih, List.filter_cons]
    simp only [fees, rslot, WarmRear2752.item, input, backRoot, show 8+i.val-8 = i.val by omega]
    by_cases h : v.testBit i.val = true
    · rw [if_pos h, if_pos h, RetainRearFields2752.fold, RetainRearFields2752.slot,
        fuel _ _ _ _ _ _ (WarmCaps2752.invoice_le ..), rear_eq]
      rfl
    · rw [if_neg h, if_neg h, out_zero]

theorem right_eq (q z v l : Nat) (big : Bool) (hv : v < 16) :
    right (input q z big) v l = RetainRearFields2752.rows q z 2 l v big := by
  have e : back (input q z big) v l =
      ([0,1,2,3] : List (Fin 4)).map (rslot q z v l big) := by rfl
  rw [right, e, rear_fold, count_eq q l v hv]
  rfl

end RetainWarmLink2752
