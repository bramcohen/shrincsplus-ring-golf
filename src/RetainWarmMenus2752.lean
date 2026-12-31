import RetainWarmPrices2752
import WarmSource2752

namespace RetainWarmLink2752
open WarmSlot2752 (menu)
open WarmPolicy2752 (policy)
open WarmChain2752 (Slot fees)
open RetainFrontFields2752 (firstList earlyList)
set_option autoImplicit false
set_option maxHeartbeats 1500000

def input (q z : Nat) (big : Bool) : WarmSource2752.Input := ⟨q,z,policy q,big⟩

theorem head_eq (q : Nat) (d : Fin 4) (b : Bool) :
    menu d.val b (policy q d.val) = firstList q d.val b := by
  rw [front_menu d.isLt]
  cases b
  · rw [near]; rfl
  · rw [far]; rfl

theorem tail_eq (q : Nat) (i : Fin 4) :
    menu (4+i.val) false (policy q (4+i.val)) = earlyList q i.val := by
  rw [early_menu (by omega) (by omega), after]
  rfl

theorem rear_eq (q : Nat) (i : Fin 4) :
    menu (8+i.val) false (policy q (8+i.val)) =
      RetainRearFields2752.levels q 2 i.val (RetainRearFields2752.depth i.val) := by
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases h with e|e|e|e
  · rw [e, show 8+0 = 8 by rfl, last8]; rfl
  · rw [e, show 8+1 = 9 by rfl, last9]; rfl
  · rw [e, show 8+2 = 10 by rfl, last10]; rfl
  · rw [e, show 8+3 = 11 by rfl, last11]; rfl

theorem fuel (s : Nat) (far : Bool) (p : Nat → Nat) (x : WarmRaw2752.Mode)
    (E : WarmPacked2752.Rows) (r : Nat) (hr : r ≤ 512) :
    WarmFeed2752.out x E (menu s far p) r = WarmCook2752.cook x E 521 (menu s far p) r := by
  refine (WarmCook2752.depth _ _ _ _ ?_ ?_ hr).symm
  · intro f hf
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hf
    change 0 < v
    unfold WarmMenuFields2752.levels at hv
    split at hv
    · simp at hv; omega
    · split at hv <;> simp at hv <;> omega
  · simp only [menu,List.length_map,WarmMenuFields2752.levels]
    split
    · decide
    · split <;> decide

end RetainWarmLink2752
