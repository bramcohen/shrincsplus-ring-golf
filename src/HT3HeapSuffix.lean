import Std

/-! SignLogHT3HeapReturn2752, completing a list and scanning the
left-major rows. The partner key need only increase within one draw. -/
namespace Alias29.U2752.Top.HeapReturn
set_option autoImplicit false

variable {α β : Type}

def suffix (key : α → Nat) (c : Nat) (xs : List α) :=
  xs.filter fun x => decide (c ≤ key x)

theorem suffix_tail {key : α → Nat} {c : Nat} {xs : List α} {x : α} {ys : List α}
    (inc : xs.Pairwise (fun a b => key a < key b)) (hit : suffix key c xs = x :: ys) :
    c ≤ key x ∧ suffix key (key x + 1) xs = ys := by
  have hx : c ≤ key x := by
    have h : x ∈ suffix key c xs := hit.symm ▸ List.mem_cons_self
    exact of_decide_eq_true (List.mem_filter.mp h).2
  refine ⟨hx,?_⟩
  have step : suffix key (key x + 1) (suffix key c xs) = suffix key (key x + 1) xs := by
    unfold suffix
    rw [List.filter_filter]
    apply congrArg (fun f => xs.filter f)
    funext a
    by_cases h : key x + 1 ≤ key a
    · simp [h,show c ≤ key a by omega]
    · simp [h]
  have ord : (suffix key c xs).Pairwise (fun a b => key a < key b) :=
    List.Pairwise.filter _ inc
  rw [hit,List.pairwise_cons] at ord
  rw [← step,hit]
  unfold suffix
  rw [List.filter_cons,if_neg (by simp),List.filter_eq_self]
  exact fun a ha => decide_eq_true (ord.1 a ha)

theorem range_order (n : Nat) (accept : Nat → Bool) (mk : Nat → α) (key : α → Nat)
    (ok : ∀ i, key (mk i) = i) :
    (((List.range n).filter accept).map mk).Pairwise (fun a b => key a < key b) := by
  rw [List.pairwise_map]
  simp only [ok]
  exact List.Pairwise.filter _ List.pairwise_lt_range

def rows (L : List α) (R : List β) :=
  L.flatMap fun x => R.map fun y => (x,y)

theorem filter_rows (agree : α × β → Bool) (L : List α) (R : List β) :
    (rows L R).filter agree =
      L.flatMap fun x => (R.filter fun y => agree (x,y)).map fun y => (x,y) := by
  unfold rows
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.filter_append,List.filter_map,ih,List.flatMap_cons]
    rfl

def remaining (x : α) (xs : List α) (right R : List β) :=
  (right.map fun y => (x,y)) ++ rows xs R

theorem row_end (x : α) (xs : List α) (R : List β) :
    remaining x xs [] R = rows xs R := rfl

theorem row_start (x : α) (xs : List α) (R : List β) :
    rows (x :: xs) R = remaining x xs R R := by rw [rows,List.flatMap_cons]; rfl

theorem row_step (agree : α × β → Bool) (x : α) (xs : List α) (y : β) (ys R : List β)
    (C used : Nat) (room : used < C) :
    ((remaining x xs (y :: ys) R).filter agree).take (C-used) =
      if agree (x,y) then (x,y) :: ((remaining x xs ys R).filter agree).take (C-(used+1))
      else ((remaining x xs ys R).filter agree).take (C-used) := by
  change (List.filter agree ((x,y) :: remaining x xs ys R)).take _ = _
  rw [List.filter_cons]
  split
  · rw [show C-used = C-(used+1)+1 by omega,List.take_succ_cons]
  · rfl

end Alias29.U2752.Top.HeapReturn
