import RetainSlotFold2752
import RetainFrontFloor2752

namespace RetainFrontFloor2752
open WarmPacked2752 WarmRaw2752 WarmDemand2752 WarmPath2752 RetainFrontFields2752
set_option autoImplicit false

theorem near_below {q k μ B : Nat} (lo : 6 ≤ q) (hi : q ≤ 19) (hk : k ≤ q)
    (hm : μ ≤ min q 8) (d : Fin 4) (big : Bool) (E : Rows) (he : Below B E) :
    Below (budget q+1+B) (strip q d.val big false E (start q (word q) d.val k μ false)) := by
  have hc := tests q d.val lo hi d.isLt
  have near : check q (word q) d.val (budget q) false = true := by
    unfold valid at hc
    unfold budget
    split <;> simp_all only [if_true, if_false, Bool.and_eq_true]
  have hr : start q (word q) d.val k μ false ≤ 512 :=
    Nat.le_trans (Nat.sub_le _ _) (WarmCaps2752.start_le _ _ _ _ _)
  simp only [strip, Bool.false_eq_true, ↓reduceIte]
  refine combine _ _ _ _ _ _ (positive q d.val false) ?_ hr ?_ he
  · rw [firstList, List.length_map]; decide
  · intro j hj p
    exact exclude near hk hm (of_path p hr (by omega))

theorem far_below {q k μ B : Nat} (lo : 6 ≤ q) (hi : q ≤ 19) (hk : k ≤ q)
    (hm : μ ≤ min q 8) (d : Fin 4) (big : Bool) (E : Rows) (he : Below B E) :
    Below (budget q+1+B) (strip q d.val big true E (start q (word q) d.val k μ true)) := by
  have hr : start q (word q) d.val k μ true ≤ 512 :=
    Nat.le_trans (Nat.sub_le _ _) (WarmCaps2752.start_le _ _ _ _ _)
  have low : Below (budget q+B) (WarmCook2752.cook (mode q big) E 521
      (firstList q d.val true) (start q (word q) d.val k μ true)) := by
    refine combine _ _ _ _ _ _ (positive q d.val true) ?_ hr ?_ he
    · rw [firstList, List.length_map]; decide
    · intro j hj p
      unfold budget at hj
      have hq : q ≤ 7 := by split at hj <;> omega
      rw [if_pos hq] at hj
      have hc := tests q d.val lo hi d.isLt
      simp only [valid, if_pos hq, Bool.and_eq_true] at hc
      exact exclude hc.2 hk hm (of_path p hr (by omega))
  intro n hn
  funext s i
  cases n with
  | zero => simp [strip, WarmRep2752.Inc, zero]
  | succ n =>
    simp only [strip, ↓reduceIte, WarmRep2752.Inc, low n (by omega), push_zero,
      zero, Nat.mul_zero]

def threshold (q v : Nat) (d : Fin 4) := budget q + 1 + (slots v d).length

theorem grouped_zero {q r b n : Nat} (lo : 6 ≤ q) (hi : q ≤ 19)
    (hr : r ≤ min 4 (q-b)) (d : Fin 4) (v : Nat) (big : Bool) (i : Nat)
    (hn : n < threshold q v d) :
    block r q (word q) d b v big n i = 0 := by
  apply largest_zero
  intro t ht
  have hm : r+t ≤ min q 8 := by omega
  have he := slots_below lo hi hm big v d
  have near := near_below lo hi (Nat.sub_le q b) hm d big _ he n hn
  have far := far_below lo hi (Nat.sub_le q b) hm d big _ he n hn
  simp only [rows, near, far, zero, Nat.add_zero]

end RetainFrontFloor2752
