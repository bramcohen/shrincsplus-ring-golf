import RetainWarmFront2752
import RetainFrontBlock2752

namespace RetainShiftPack2752
open RetainWarmLink2752 (input fuel head_eq tail_eq keys_eq later anchor_eq)
open WarmChain2752 (stack fees out_zero)
open WarmSource2752 (frontRoot pad)
open RetainFrontFields2752 (slots)
set_option autoImplicit false
set_option maxHeartbeats 1800000

def roots (μ q z m k j : Nat) (far : Bool) :=
  if j < 4 then RetainFrontFields2752.start q z j k μ far
  else if m.testBit (j-4) then RetainFrontFields2752.root q z (j-4) μ else 0

def fslot (μ q z m k : Nat) (big : Bool) :=
  let x := input q z big
  WarmFront2752.item (pad x 170) x.policy (roots μ q z m k)

theorem early_fold (μ q z m k : Nat) (big : Bool) (ds : List (Fin 4)) :
    stack (ds.map (fun i => fslot μ q z m k big (4+i.val,false))) =
      RetainFrontFields2752.fold q z μ big (ds.filter fun i => m.testBit i.val) := by
  induction ds with
  | nil => rfl
  | cons i ds ih =>
    rw [List.map_cons, stack, ih, List.filter_cons]
    simp only [fees, fslot, WarmFront2752.item, input, roots,
      show ¬4+i.val < 4 by omega, if_false, show 4+i.val-4 = i.val by omega]
    by_cases h : m.testBit i.val = true
    · rw [if_pos h, if_pos h, RetainFrontFields2752.fold,
        fuel _ _ _ _ _ (RetainFrontFields2752.root q z i.val μ) (Nat.le_trans (Nat.sub_le ..) (WarmCaps2752.invoice_le ..)), tail_eq]
      rfl
    · rw [if_neg h, if_neg h, out_zero]

theorem side_eq (μ q z m k : Nat) (big far : Bool) (d : Fin 4) :
    stack (WarmFront2752.side (pad (input q z big) 170) (input q z big).policy
      (roots μ q z m k) d.val far) =
    WarmCook2752.cook (RetainFrontFields2752.mode q big)
      (RetainFrontFields2752.fold q z μ big (slots m d)) 521
      (RetainFrontFields2752.firstList q d.val far) (RetainFrontFields2752.start q z d.val k μ far) := by
  have e : (later d).filter (fun i => m.testBit i.val) = slots m d := by
    rw [later, List.filter_filter, slots]
  change stack ((WarmFront2752.keys d.val far).map (fslot μ q z m k big)) = _
  rw [keys_eq, List.map_cons, List.map_map, stack]
  simp only [Function.comp_def]
  rw [early_fold, e]
  simp only [fees, fslot, WarmFront2752.item, input, roots, d.isLt, if_true]
  rw [fuel _ _ _ _ _ (RetainFrontFields2752.start q z d.val k μ far) (Nat.le_trans (Nat.sub_le ..) (WarmCaps2752.start_le ..)), head_eq]
  rfl

end RetainShiftPack2752
