import Uniform2752InteriorBandSieveUpperRef
import Uniform2752InteriorBandSieveGroup

/-!
`extraRef` by key tables, one per column.

`extraRef q r caps i h col` sums, over the distinct keys of `entries` in
column `col` with `i` erased ages, `fee · mult` times entry `h - i` of the
maximum over the key's menu. `extra_split` restricts the keys and their profile
lists to the entries of that column, `mxOf_getD` reads the maximum entrywise,
and `mxOf_congr` shows that it depends only on the members of the menu. So
`group_sum` applies to the entries of one column with any row table that
passes the walk (`extra_table`).
-/

namespace Uniform2752InteriorBandSieveExtraGroup
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveBinsRef Uniform2752InteriorBandSieveShortRef
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveGroup

/-! ## Maxima of lists -/

theorem foldl_max_le (M : Nat) : ∀ (l : List Nat) (a : Nat), l.foldl max a ≤ M ↔ a ≤ M ∧ ∀ x ∈ l, x ≤ M
  | [], a => by simp
  | x :: l, a => by
    rw [List.foldl_cons, foldl_max_le M l (max a x)]
    simp only [List.mem_cons, forall_eq_or_imp, Nat.max_le]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩

theorem foldl_max_congr {δ : Type} (g : δ → Nat) (l l' : List δ) (h : ∀ x, x ∈ l ↔ x ∈ l') :
    (l.map g).foldl max 0 = (l'.map g).foldl max 0 := by
  have key : ∀ M, (l.map g).foldl max 0 ≤ M ↔ (l'.map g).foldl max 0 ≤ M := by
    intro M
    rw [foldl_max_le, foldl_max_le]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Nat.zero_le, true_and]
    exact ⟨fun h1 x hx => h1 x ((h x).mpr hx), fun h1 x hx => h1 x ((h x).mp hx)⟩
  exact Nat.le_antisymm ((key _).mpr (Nat.le_refl _)) ((key _).mp (Nat.le_refl _))

/-! ## The menu maximum entrywise -/

theorem getD_append_replicate (t : List Nat) (n l : Nat) : (t ++ List.replicate n 0).getD l 0 = t.getD l 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  by_cases h : l < t.length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (l := t) (by omega)]
    by_cases h2 : l - t.length < n
    · rw [List.getElem?_replicate, if_pos h2]
      rfl
    · rw [List.getElem?_eq_none (by simp; omega)]

theorem getD_zipWith_max (a b : List Nat) (l : Nat) (hb : a.length ≤ b.length) :
    (List.zipWith max a b).getD l 0 = if l < a.length then max (a.getD l 0) (b.getD l 0) else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  by_cases h : l < a.length
  · rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (show l < b.length by omega), if_pos h]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, List.getElem?_eq_getElem (show l < b.length by omega)]
  · rw [List.getElem?_eq_none (show a.length ≤ l by omega), if_neg h]
    rfl

/-- The fold of `mxOf`, from any start of the right length. -/
theorem mx_fold (q r i : Nat) : ∀ (menu : List (Nat × Nat × Int)) (acc : List Nat), acc.length = CUT + 1 - i →
    ∀ l, (menu.foldl (fun acc x => List.zipWith max acc ((terms q r i x.1 x.2.1 x.2.2) ++ List.replicate (CUT + 1 - i) 0))
      acc).getD l 0 =
      if l < CUT + 1 - i then (menu.map fun x => (terms q r i x.1 x.2.1 x.2.2).getD l 0).foldl max (acc.getD l 0)
      else 0
  | [], acc, hl, l => by
    simp only [List.foldl_nil, List.map_nil]
    split
    · rfl
    · rename_i h
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
  | x :: menu, acc, hl, l => by
    have hlen : (List.zipWith max acc ((terms q r i x.1 x.2.1 x.2.2) ++ List.replicate (CUT + 1 - i) 0)).length =
        CUT + 1 - i := by
      rw [List.length_zipWith, List.length_append, List.length_replicate, hl]
      omega
    rw [List.foldl_cons, mx_fold q r i menu _ hlen l, List.map_cons, List.foldl_cons]
    split
    · rename_i h
      rw [getD_zipWith_max _ _ _ (by rw [List.length_append, List.length_replicate, hl]; omega), if_pos (by omega),
        getD_append_replicate]
    · rfl

theorem mxOf_getD (q r i : Nat) (menu : List (Nat × Nat × Int)) (l : Nat) :
    (mxOf q r i menu).getD l 0 =
      if l < CUT + 1 - i then (menu.map fun x => (terms q r i x.1 x.2.1 x.2.2).getD l 0).foldl max 0 else 0 := by
  unfold mxOf
  rw [mx_fold q r i menu _ (List.length_replicate ..) l]
  split
  · rename_i h
    congr 1
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos h]
    rfl
  · rfl

theorem mxOf_congr (q r i : Nat) (m m' : List (Nat × Nat × Int)) (h : ∀ x, x ∈ m ↔ x ∈ m') (l : Nat) :
    (mxOf q r i m).getD l 0 = (mxOf q r i m').getD l 0 := by
  rw [mxOf_getD, mxOf_getD, foldl_max_congr _ m m' h]

/-! ## One column -/

/-- The weight of a key and a profile list in `extraRef q r caps i h col`. -/
def G (q r : Nat) (caps : List Nat) (i h : Nat) (k : BinKey) (P : List Profile) : Nat :=
  if k.2.1.length == i then
    (if i ≤ h then k.2.2.2.2 * k.2.2.1 *
      (mxOf q r i (dedup (P.map fun x => (x.1, x.2.1, mandatory caps x.2.2.2 x.2.2.1)))).getD (h - i) 0 else 0)
  else 0

theorem G_congr (q r : Nat) (caps : List Nat) (i h : Nat) (k : BinKey) (P P' : List Profile)
    (hP : ∀ x, x ∈ P ↔ x ∈ P') : G q r caps i h k P = G q r caps i h k P' := by
  unfold G
  rw [mxOf_congr q r i _ (dedup (P'.map fun x => (x.1, x.2.1, mandatory caps x.2.2.2 x.2.2.1))) (fun x => by
    rw [mem_dedup, mem_dedup, List.mem_map, List.mem_map]
    exact ⟨fun ⟨y, hy, e⟩ => ⟨y, (hP y).mp hy, e⟩, fun ⟨y, hy, e⟩ => ⟨y, (hP y).mpr hy, e⟩⟩)]

/-- The entries of one column. -/
def entriesAt (col : Nat) : List (BinKey × Profile) := entries.filter fun e => e.1.2.2.2.1 == col

theorem sum_filter_eq {δ : Type} (p : δ → Bool) (f : δ → Nat) (l : List δ) :
    ((l.filter p).map f).sum = (l.map fun x => if p x then f x else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    split <;> simp [*]

theorem nodup_filter {δ : Type} (p : δ → Bool) : ∀ l : List δ, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.filter_cons]
    split
    · exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_filter.mp hm).1, nodup_filter p l h.2⟩
    · exact nodup_filter p l h.2

theorem filter_filter_key (col : Nat) (k : BinKey) (hk : k.2.2.2.1 = col) :
    (entriesAt col).filter (fun e => e.1 == k) = entries.filter (fun e => e.1 == k) := by
  unfold entriesAt
  rw [List.filter_filter]
  congr 1
  funext e
  by_cases he : e.1 = k
  · simp [he, hk]
  · simp [he]

theorem extra_split (q r : Nat) (caps : List Nat) (i h col : Nat) :
    extraRef q r caps i h col =
      ((keysOf (entriesAt col)).map fun k => G q r caps i h k (itemsOf (entriesAt col) k)).sum := by
  unfold extraRef
  have e1 : binKeys = keysOf entries := rfl
  rw [e1]
  -- both key lists are nodup with the same members
  have hmem : ∀ k, k ∈ (keysOf entries).filter (fun k => k.2.1.length == i && k.2.2.2.1 == col) ↔
      k ∈ (keysOf (entriesAt col)).filter (fun k => k.2.1.length == i) := by
    intro k
    simp only [List.mem_filter, keysOf, mem_dedup, List.mem_map, entriesAt, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨⟨e, he, rfl⟩, h1, h2⟩
      exact ⟨⟨e, ⟨he, h2⟩, rfl⟩, h1⟩
    · rintro ⟨⟨e, ⟨he, h2⟩, rfl⟩, h1⟩
      exact ⟨⟨e, he, rfl⟩, h1, h2⟩
  have n1 := nodup_filter (fun k : BinKey => k.2.1.length == i && k.2.2.2.1 == col) _ (nodup_keysOf entries)
  have n2 := nodup_filter (fun k : BinKey => k.2.1.length == i) _ (nodup_keysOf (entriesAt col))
  have hs := sum_nodup_eq (fun k : BinKey =>
    if i ≤ h then k.2.2.2.2 * k.2.2.1 * (mxOf q r i (menuOf caps k)).getD (h - i) 0 else 0) _ _ n1 n2 hmem
  rw [hs, sum_filter_eq]
  refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
  have hcol : k.2.2.2.1 = col := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((mem_dedup _ _).mp hk)
    simpa using (List.mem_filter.mp he).2
  unfold G menuOf profilesOf
  rw [itemsOf, filter_filter_key col k hcol]

/-- `extraRef` from a checked row table of one column. -/
theorem extra_table (enc : BinKey → Nat) (n m col : Nat) (T : List (Nat × BinKey × List Profile))
    (hw : walk (coded enc n (entriesAt col)) (msortF m T) = true) (hi : incr ((msortF m T).map (·.1)) = true)
    (q r : Nat) (caps : List Nat) (i h : Nat) :
    extraRef q r caps i h col = (T.map fun row => G q r caps i h row.2.1 row.2.2).sum := by
  rw [extra_split]
  exact group_sum enc n m _ T hw hi _ (G_congr q r caps i h)

end Uniform2752InteriorBandSieveExtraGroup
