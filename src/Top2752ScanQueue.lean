import Top2752ScanRep

/-!
# The partner queue as a scan from the cursor

Status: proves the list facts that link the machine's partner cursor to the model's queue; not
shown: the machine run itself (`Top2752ScanPartner`).

Definitions. `scanList g c B` lists the indices `c ≤ i < B` with `g i`, in order.

Statements.
* `scanList_cons`: if `scanList g c B = i :: L`, then `i` is the first index from `c` with `g`, and
  `L = scanList g (i + 1) B`; `scanList_nil`: if it is empty, no index in `[c, B)` has `g`.
* `queue_even`, `queue_odd`: when the children have made the draws that `Cursor` records (half-step
  `t` just completed), the queue left after dropping partners below `c` is the scan from `c` over
  the `partners t` partners, paired with the drawn entry `t / 2`:
  `(newP j X Y t).filter (c ≤ partnerIdx t ·) = (scanList g c (partners t)).map pair`.
-/

namespace Alias29.U2752.Top.Mem
open Alias29.Images
set_option autoImplicit false

/-- Indices `c ≤ i < B` with `g i`, in increasing order. -/
def scanList (g : Nat → Bool) (c B : Nat) : List Nat := (List.range' c (B - c)).filter g

theorem scanList_ge {g : Nat → Bool} {c B : Nat} (h : B ≤ c) : scanList g c B = [] := by
  unfold scanList; rw [Nat.sub_eq_zero_of_le h]; rfl

theorem scanList_step {g : Nat → Bool} {c B : Nat} (h : c < B) :
    scanList g c B = if g c then c :: scanList g (c + 1) B else scanList g (c + 1) B := by
  unfold scanList
  rw [show B - c = (B - (c + 1)) + 1 by omega, List.range'_succ, List.filter_cons]

theorem scanList_cons {g : Nat → Bool} : ∀ (k c B i : Nat) (L : List Nat), B - c = k →
    scanList g c B = i :: L →
    c ≤ i ∧ i < B ∧ g i = true ∧ (∀ m, c ≤ m → m < i → g m = false) ∧ L = scanList g (i + 1) B
  | 0, c, B, i, L, hk, h => by rw [scanList_ge (by omega)] at h; cases h
  | k + 1, c, B, i, L, hk, h => by
    rw [scanList_step (by omega)] at h
    by_cases gc : g c = true
    · rw [if_pos gc] at h
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact ⟨le_rfl, by omega, gc, fun m h1 h2 => absurd h2 (by omega), rfl⟩
    · rw [if_neg gc] at h
      obtain ⟨a1, a2, a3, a4, a5⟩ := scanList_cons k (c + 1) B i L (by omega) h
      refine ⟨by omega, a2, a3, fun m h1 h2 => ?_, a5⟩
      by_cases e : m = c
      · subst e; simpa using gc
      · exact a4 m (by omega) h2

theorem scanList_nil {g : Nat → Bool} : ∀ (k c B : Nat), B - c = k → scanList g c B = [] →
    ∀ m, c ≤ m → m < B → g m = false
  | 0, c, B, hk, _, m, h1, h2 => absurd h2 (by omega)
  | k + 1, c, B, hk, h, m, h1, h2 => by
    rw [scanList_step (by omega)] at h
    by_cases gc : g c = true
    · rw [if_pos gc] at h; cases h
    · rw [if_neg gc] at h
      by_cases e : m = c
      · subst e; simpa using gc
      · exact scanList_nil k (c + 1) B (by omega) h m (by omega) h2

theorem scanList_skip {g : Nat → Bool} {c i B : Nat} (hc : c ≤ i)
    (no : ∀ m, c ≤ m → m < i → g m = false) : scanList g c B = scanList g i B := by
  induction i, hc using Nat.le_induction with
  | base => rfl
  | succ i hci ih =>
    rw [ih (fun m h1 h2 => no m h1 (by omega))]
    by_cases hB : i < B
    · rw [scanList_step hB, if_neg (by rw [no i hci (by omega)]; decide)]
    · rw [scanList_ge (by omega), scanList_ge (by omega)]

theorem filter_range (g : Nat → Bool) (c B : Nat) :
    ((List.range B).filter g).filter (fun i => decide (c ≤ i)) = scanList g c B := by
  unfold scanList
  rw [List.filter_filter, List.range_eq_range']
  by_cases h : c ≤ B
  · rw [show B = c + (B - c) by omega, ← List.range'_append, Nat.zero_add,
      show c + (B - c) - c = B - c by omega, List.filter_append]
    have a : (List.range' 0 c).filter (fun i => decide (c ≤ i) && g i) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rw [List.mem_range'] at hx
      simp; omega
    have b : (List.range' c (B - c)).filter (fun i => decide (c ≤ i) && g i) =
        (List.range' c (B - c)).filter g := by
      apply List.filter_congr
      intro x hx
      rw [List.mem_range'] at hx
      simp; omega
    rw [a, Nat.one_mul, b, List.nil_append]
  · rw [show B - c = 0 by omega, List.range'_zero, List.filter_nil, List.filter_eq_nil_iff]
    intro x hx
    rw [List.mem_range'] at hx
    simp; omega

theorem queue_even {j t c : Nat} {X Y : List Ent} (ht : t % 2 = 0)
    (hX : t / 2 < X.length) (hY : t / 2 ≤ Y.length) :
    (newP j X Y t).filter (fun p => decide (c ≤ partnerIdx t p)) =
      (scanList (fun i => agree j X[t / 2].v (Y.getD i default).v) c (partners t)).map
        (fun i => (t / 2, i)) := by
  unfold newP
  rw [if_pos ht, List.getElem?_eq_getElem hX]
  dsimp only
  rw [Nat.min_eq_left hY, List.filter_map, show partners t = t / 2 by unfold partners; omega,
    ← filter_range]
  congr 1
  apply List.filter_congr
  intro x _
  simp [partnerIdx, ht]

theorem queue_odd {j t c : Nat} {X Y : List Ent} (ht : t % 2 = 1)
    (hY : t / 2 < Y.length) (hX : t / 2 + 1 ≤ X.length) :
    (newP j X Y t).filter (fun p => decide (c ≤ partnerIdx t p)) =
      (scanList (fun i => agree j (X.getD i default).v Y[t / 2].v) c (partners t)).map
        (fun i => (i, t / 2)) := by
  unfold newP
  rw [if_neg (by omega), List.getElem?_eq_getElem hY]
  dsimp only
  rw [Nat.min_eq_left hX, List.filter_map, show partners t = t / 2 + 1 by unfold partners; omega,
    ← filter_range]
  congr 1
  apply List.filter_congr
  intro x _
  simp [partnerIdx, ht]

end Alias29.U2752.Top.Mem
