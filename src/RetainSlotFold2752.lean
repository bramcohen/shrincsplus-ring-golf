import RetainSlotMask2752
import RetainFrontSupport2752

namespace RetainFrontFloor2752
open WarmPacked2752 WarmRaw2752 WarmDemand2752 WarmPath2752 RetainFrontFields2752
set_option autoImplicit false

def Below (B : Nat) (E : Rows) := ∀ n < B, E n = zero

theorem combine (x : Mode) (fs : List Level) (r A B : Nat) (E : Rows)
    (pos : ∀ f ∈ fs, 0 < f.v) (len : fs.length ≤ 8) (hr : r ≤ 512)
    (dead : ∀ k < A, ¬Path fs r k) (he : Below B E) :
    Below (A+B) (WarmCook2752.cook x E 521 fs r) := by
  rw [WarmCook2752.depth x E fs r pos len hr]
  intro n hn
  apply feed_supported x E fs n r
  intro k hk hp
  have h : A ≤ k := Nat.le_of_not_lt (fun ha => dead k ha hp)
  exact he _ (by omega)

theorem early_pos (q i : Nat) : ∀ f ∈ earlyList q i, 0 < f.v := by
  intro f hf
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
  have h := List.mem_range.mp hj
  change 0 < RetainRearFields2752.credit 8 j
  have h' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases h' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem fold_below {q μ : Nat} (lo : 6 ≤ q) (hi : q ≤ 19) (hm : μ ≤ min q 8)
    (big : Bool) (is : List (Fin 4)) (pos : ∀ i ∈ is, 0 < i.val) :
    Below is.length (fold q (word q) μ big is) := by
  induction is with
  | nil => exact fun n hn => False.elim (Nat.not_lt_zero n hn)
  | cons i is ih =>
    have hi' := pos i (by simp)
    have hr : root q (word q) i.val μ ≤ 512 :=
      Nat.le_trans (Nat.sub_le _ _) (WarmCaps2752.invoice_le _ _ _ _)
    rw [fold, List.length_cons, Nat.add_comm]
    refine combine _ _ _ _ _ _ (early_pos q i.val) ?_ hr ?_ (ih fun j hj => pos j (by simp [hj]))
    · rw [earlyList, List.length_map, List.length_range]; decide
    · intro k hk path
      exact slot_dead lo hi hi' i.isLt hm (of_path path hr (by omega))

theorem slots_below {q μ : Nat} (lo : 6 ≤ q) (hi : q ≤ 19) (hm : μ ≤ min q 8)
    (big : Bool) (v : Nat) (d : Fin 4) :
    Below (slots v d).length (fold q (word q) μ big (slots v d)) := by
  apply fold_below lo hi hm
  intro i hi
  have h := (List.mem_filter.mp hi).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  omega

end RetainFrontFloor2752
