import RetainWarmMenus2752

namespace RetainWarmLink2752
open WarmChain2752 (stack fees out_zero)
open WarmSource2752 (frontRoot pad)
open RetainFrontFields2752 (slots)
set_option autoImplicit false
set_option maxHeartbeats 1800000

def fslot (q z m k : Nat) (big : Bool) :=
  let x := input q z big
  WarmFront2752.item (pad x 170) x.policy (frontRoot x m k)

def later (d : Fin 4) :=
  ([0,1,2,3] : List (Fin 4)).filter fun i => decide (d.val < i.val)

theorem keys_eq (d : Fin 4) (far : Bool) :
    WarmFront2752.keys d.val far =
      (d.val,far)::((later d).map fun i => (4+i.val,false)) := by
  unfold later
  have h : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 ∨ d.val = 3 := by omega
  rcases h with e|e|e|e <;> rw [e] <;> rfl

theorem early_fold (q z m k : Nat) (big : Bool) (ds : List (Fin 4)) :
    stack (ds.map (fun i => fslot q z m k big (4+i.val,false))) =
      RetainFrontFields2752.fold q z 0 big (ds.filter fun i => m.testBit i.val) := by
  induction ds with
  | nil => rfl
  | cons i ds ih =>
    rw [List.map_cons, stack, ih, List.filter_cons]
    simp only [fees, fslot, WarmFront2752.item, input, frontRoot,
      show ¬4+i.val < 4 by omega, if_false, show 4+i.val-4 = i.val by omega]
    by_cases h : m.testBit i.val = true
    · rw [if_pos h, if_pos h, RetainFrontFields2752.fold,
        fuel _ _ _ _ _ _ (WarmCaps2752.invoice_le ..), tail_eq]
      rw [RetainFrontFields2752.root, Nat.zero_mul, Nat.sub_zero, show 4+i.val+25 = 29+i.val by omega]
      rfl
    · rw [if_neg h, if_neg h, out_zero]

theorem side_eq (q z m k : Nat) (big far : Bool) (d : Fin 4) :
    stack (WarmFront2752.side (pad (input q z big) 170) (input q z big).policy
      (frontRoot (input q z big) m k) d.val far) =
    WarmCook2752.cook (RetainFrontFields2752.mode q big)
      (RetainFrontFields2752.fold q z 0 big (slots m d)) 521
      (RetainFrontFields2752.firstList q d.val far) (WarmCaps2752.start z q d.val k far) := by
  have e : (later d).filter (fun i => m.testBit i.val) = slots m d := by
    rw [later, List.filter_filter, slots]
  change stack ((WarmFront2752.keys d.val far).map (fslot q z m k big)) = _
  rw [keys_eq, List.map_cons, List.map_map, stack]
  simp only [Function.comp_def]
  rw [early_fold, e]
  simp only [fees, fslot, WarmFront2752.item, input, frontRoot, d.isLt, if_true]
  rw [fuel _ _ _ _ _ _ (WarmCaps2752.start_le ..), head_eq]
  rfl

end RetainWarmLink2752
