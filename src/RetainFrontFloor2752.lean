import RetainFrontSupport2752
import RetainFrontChecks2752
import RetainFrontBlock2752

namespace RetainFrontFloor2752
open RetainFrontFields2752 WarmDemand2752 WarmPacked2752 WarmRaw2752
set_option autoImplicit false

theorem positive (q d : Nat) (far : Bool) : ∀ f ∈ firstList q d far, 0 < f.v := by
  intro f hf
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
  change 0 < RetainRearFields2752.credit 8 j
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem dead {q d k μ n a : Nat} {far : Bool}
    (hc : check q (word q) d a far = true) (hk : k ≤ q) (hm : μ ≤ min q 8)
    (hn : n ≤ a) (x : WarmRaw2752.Mode) (E : Rows) :
    WarmCook2752.cook x E 521 (firstList q d far)
      (start q (word q) d k μ far) n = zero := by
  have hr : start q (word q) d k μ far ≤ 512 :=
    Nat.le_trans (Nat.sub_le _ _) (WarmCaps2752.start_le _ _ _ _ _)
  rw [WarmCook2752.depth _ _ _ _ (positive q d far) (by rw [firstList, List.length_map]; decide) hr]
  exact dead_feed x E _ _ _ _ hr hn (exclude hc hk hm)

def budget (q : Nat) : Nat := if q ≤ 7 then 1 else 0

theorem rows_zero {q k μ n : Nat} (lo : 6 ≤ q) (hi : q ≤ 19) (hk : k ≤ q)
    (hm : μ ≤ min q 8) (hn : n ≤ budget q) (d : Fin 4) (v : Nat) (big : Bool) (s i : Nat) :
    rows μ q (word q) d k v big n s i = 0 := by
  have hc := tests q d.val lo hi d.isLt
  have near : check q (word q) d.val (budget q) false = true := by
    unfold valid at hc
    unfold budget
    split <;> simp_all only [if_true, if_false, Bool.and_eq_true]
  unfold rows
  simp only [strip, Bool.false_eq_true, ↓reduceIte, dead near hk hm hn, zero, Nat.zero_add]
  cases n with
  | zero => simp [WarmRep2752.Inc, zero]
  | succ n =>
    unfold budget at hn
    have h : q ≤ 7 := by split at hn <;> omega
    rw [if_pos h] at hn
    simp only [valid, if_pos h, Bool.and_eq_true] at hc
    rw [WarmRep2752.Inc, dead hc.2 hk hm (show n ≤ 0 by omega), WarmRaw2752.push_zero]
    simp [zero]

theorem largest_zero (f : Nat → Nat) (a : Nat) (h : ∀ t ≤ a, f t = 0) :
    largest f a = 0 := by
  induction a with
  | zero => exact h 0 (Nat.le_refl _)
  | succ a ih =>
    rw [largest, ih (fun t ht => h t (by omega)), h _ (Nat.le_refl _), Nat.max_self]

theorem block_zero {q r b n : Nat} (lo : 6 ≤ q) (hi : q ≤ 19)
    (hr : r ≤ min 4 (q-b)) (hn : n ≤ budget q) (d : Fin 4) (v : Nat) (big : Bool) (i : Nat) :
    block r q (word q) d b v big n i = 0 := by
  apply largest_zero
  intro t ht
  exact rows_zero lo hi (Nat.sub_le q b) (show r+t ≤ min q 8 by omega) hn d v big 0 i

end RetainFrontFloor2752
