import Uniform2752InteriorBandSieveShortRef

/-!
Grouping certificates. A reference sum over the distinct keys of a list of
`(key, item)` pairs, each key weighed with the list of its distinct items,
equals the sum over a literal table of `(code, key, items)` rows once a
kernel walk accepts the table against the pairs sorted by code (`group_sum`).

Only membership matters on both sides, so the sort need only keep the
members of its input (`mem_msortF`), whatever its fuel, and no sortedness
is proved: an unsorted input can only make the walk fail. The codes need
not be injective either: rows with strictly increasing codes have distinct
keys because each row's code is the code of its key.
-/

namespace Uniform2752InteriorBandSieveGroup
open Uniform2752InteriorBandSieveShortRef

/-! ## dedup -/

section
variable {α : Type} [BEq α] [LawfulBEq α]

theorem mem_dedup (a : α) : ∀ l : List α, a ∈ dedup l ↔ a ∈ l
  | [] => by simp [dedup]
  | x :: xs => by
    unfold dedup
    split
    · rename_i h
      rw [mem_dedup a xs, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h')
        · exact List.contains_iff_mem.mp h
        · exact h'
    · rw [List.mem_cons, mem_dedup a xs, List.mem_cons]

theorem nodup_dedup : ∀ l : List α, (dedup l).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
    unfold dedup
    split
    · exact nodup_dedup xs
    · rename_i h
      refine List.nodup_cons.mpr ⟨?_, nodup_dedup xs⟩
      rw [mem_dedup]
      intro hx
      exact h (List.contains_iff_mem.mpr hx)

end

/-! ## Sums over lists with the same members -/

theorem sum_map_append {γ : Type} (g : γ → Nat) (u v : List γ) :
    ((u ++ v).map g).sum = (u.map g).sum + (v.map g).sum := by
  rw [List.map_append, List.sum_append]

theorem sum_nodup_eq {γ : Type} (g : γ → Nat) : ∀ (l₁ l₂ : List γ), l₁.Nodup → l₂.Nodup →
    (∀ a, a ∈ l₁ ↔ a ∈ l₂) → (l₁.map g).sum = (l₂.map g).sum
  | [], l₂, _, _, h => by
    cases l₂ with
    | nil => rfl
    | cons b _ => exact absurd ((h b).mpr (List.mem_cons_self ..)) (List.not_mem_nil)
  | a :: t, l₂, h₁, h₂, h => by
    obtain ⟨u, v, rfl⟩ := List.append_of_mem ((h a).mp (List.mem_cons_self ..))
    have hn := List.nodup_cons.mp h₁
    have huv : (u ++ v).Nodup := by
      have := h₂
      rw [List.nodup_append] at this ⊢
      obtain ⟨hu, hav, hd⟩ := this
      refine ⟨hu, (List.nodup_cons.mp hav).2, fun x hx y hy => hd x hx y (List.mem_cons_of_mem _ hy)⟩
    have hna : a ∉ u ++ v := by
      intro ha
      rw [List.nodup_append] at h₂
      obtain ⟨_, hav, hd⟩ := h₂
      rcases List.mem_append.mp ha with hu | hv
      · exact hd a hu a (List.mem_cons_self ..) rfl
      · exact (List.nodup_cons.mp hav).1 hv
    have ht : ∀ x, x ∈ t ↔ x ∈ u ++ v := by
      intro x
      constructor
      · intro hx
        have h1 := (h x).mp (List.mem_cons_of_mem _ hx)
        rw [List.mem_append, List.mem_cons] at h1
        rw [List.mem_append]
        rcases h1 with h1 | rfl | h1
        · exact Or.inl h1
        · exact absurd hx hn.1
        · exact Or.inr h1
      · intro hx
        have h1 : x ∈ u ++ a :: v := by
          rw [List.mem_append] at hx ⊢
          rcases hx with hx | hx
          · exact Or.inl hx
          · exact Or.inr (List.mem_cons_of_mem _ hx)
        rcases List.mem_cons.mp ((h x).mpr h1) with rfl | h2
        · exact absurd hx hna
        · exact h2
    rw [List.map_cons, List.sum_cons, sum_nodup_eq g t (u ++ v) hn.2 huv ht, sum_map_append, sum_map_append,
      List.map_cons, List.sum_cons]
    omega

/-! ## A merge sort that keeps members -/

section
variable {γ : Type}

def mergeF : Nat → List (Nat × γ) → List (Nat × γ) → List (Nat × γ)
  | 0, l₁, l₂ => l₁ ++ l₂
  | _ + 1, [], l₂ => l₂
  | _ + 1, l₁, [] => l₁
  | f + 1, a :: l₁, b :: l₂ =>
    if a.1 ≤ b.1 then a :: mergeF f l₁ (b :: l₂) else b :: mergeF f (a :: l₁) l₂

theorem mem_mergeF (x : Nat × γ) : ∀ f l₁ l₂, x ∈ mergeF f l₁ l₂ ↔ x ∈ l₁ ∨ x ∈ l₂
  | 0, l₁, l₂ => by simp [mergeF]
  | _ + 1, [], l₂ => by simp [mergeF]
  | _ + 1, a :: l₁, [] => by simp [mergeF]
  | f + 1, a :: l₁, b :: l₂ => by
    unfold mergeF
    split
    · rw [List.mem_cons, mem_mergeF x f l₁ (b :: l₂)]
      simp only [List.mem_cons, or_assoc, or_comm, or_left_comm]
    · rw [List.mem_cons, mem_mergeF x f (a :: l₁) l₂]
      simp only [List.mem_cons, or_assoc, or_comm, or_left_comm]

def evens : List γ → List γ
  | [] => []
  | [a] => [a]
  | a :: _ :: l => a :: evens l

def odds : List γ → List γ
  | [] => []
  | [_] => []
  | _ :: b :: l => b :: odds l

theorem mem_evens_odds (x : γ) : ∀ l : List γ, x ∈ l ↔ x ∈ evens l ∨ x ∈ odds l
  | [] => by simp [evens, odds]
  | [a] => by simp [evens, odds]
  | a :: b :: l => by
    simp only [evens, odds, List.mem_cons]
    rw [mem_evens_odds x l]
    simp only [or_assoc, or_comm, or_left_comm]

def msortF : Nat → List (Nat × γ) → List (Nat × γ)
  | 0, l => l
  | f + 1, l =>
    match l with
    | [] => []
    | [a] => [a]
    | _ :: _ :: _ => mergeF l.length (msortF f (evens l)) (msortF f (odds l))

theorem mem_msortF (x : Nat × γ) : ∀ f l, x ∈ msortF f l ↔ x ∈ l
  | 0, l => Iff.rfl
  | f + 1, l => by
    unfold msortF
    split
    · exact Iff.rfl
    · exact Iff.rfl
    · rename_i a b t
      rw [mem_mergeF, mem_msortF x f, mem_msortF x f, ← mem_evens_odds]

end

/-! ## The walk -/

section
variable {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]

theorem mem_takeWhile_imp {γ : Type} (p : γ → Bool) (x : γ) : ∀ l : List γ, x ∈ l.takeWhile p → p x = true
  | [], h => by simp at h
  | y :: l, h => by
    simp only [List.takeWhile_cons] at h
    split at h
    · rename_i hy
      rcases List.mem_cons.mp h with rfl | h
      · exact hy
      · exact mem_takeWhile_imp p x l h
    · simp at h

/-- Each table row `(code, key, items)` takes the block of sorted pairs with
its code: all have its key, each item is listed, each listed item occurs. -/
def walk : List (Nat × α × β) → List (Nat × α × List β) → Bool
  | S, [] => S.isEmpty
  | S, (e, a, P) :: T =>
    let blk := S.takeWhile fun s => s.1 == e
    (!blk.isEmpty) && blk.all (fun s => s.2.1 == a && P.contains s.2.2) &&
      P.all (fun x => blk.any fun s => s.2.2 == x) && walk (S.dropWhile fun s => s.1 == e) T

/-- Strictly increasing codes. -/
def incr : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => decide (a < b) && incr (b :: l)

theorem walk_sound (enc : α → Nat) : ∀ (T : List (Nat × α × List β)) (S : List (Nat × α × β)),
    walk S T = true → (∀ s ∈ S, s.1 = enc s.2.1) →
    (∀ s ∈ S, ∃ r ∈ T, r.2.1 = s.2.1 ∧ s.2.2 ∈ r.2.2) ∧
    (∀ r ∈ T, ∀ x ∈ r.2.2, (r.2.1, x) ∈ S.map (·.2)) ∧
    (∀ r ∈ T, r.1 = enc r.2.1)
  | [], S, h, _ => by
    simp only [walk, List.isEmpty_iff] at h
    subst h
    simp
  | (e, a, P) :: T, S, h, hS => by
    simp only [walk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
      List.any_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    obtain ⟨⟨⟨hne, hblk⟩, hP⟩, hrest⟩ := h
    have hsplit := List.takeWhile_append_dropWhile (p := fun s : Nat × α × β => s.1 == e) (l := S)
    have hS' : ∀ s ∈ S.dropWhile (fun s => s.1 == e), s.1 = enc s.2.1 := fun s hs =>
      hS s ((List.dropWhile_sublist _).mem hs)
    obtain ⟨i1, i2, i3⟩ := walk_sound enc T _ hrest hS'
    have hcode : e = enc a := by
      obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
      have h1 := mem_takeWhile_imp _ _ _ hs
      simp only [beq_iff_eq] at h1
      have h2 := hblk s hs
      rw [← h1, hS s ((List.takeWhile_sublist _).mem hs), h2.1]
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      rw [← hsplit, List.mem_append] at hs
      rcases hs with hs | hs
      · exact ⟨(e, a, P), List.mem_cons_self .., (hblk s hs).1.symm, (hblk s hs).2⟩
      · obtain ⟨r, hr, h1, h2⟩ := i1 s hs
        exact ⟨r, List.mem_cons_of_mem _ hr, h1, h2⟩
    · intro r hr x hx
      rcases List.mem_cons.mp hr with rfl | hr
      · obtain ⟨s, hs, hsx⟩ := hP x hx
        have hsS := (List.takeWhile_sublist _).mem hs
        refine List.mem_map.mpr ⟨s, hsS, ?_⟩
        rw [← hsx, ← (hblk s hs).1]
      · have := i2 r hr x hx
        obtain ⟨s, hs, hsx⟩ := List.mem_map.mp this
        exact List.mem_map.mpr ⟨s, (List.dropWhile_sublist _).mem hs, hsx⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hcode
      · exact i3 r hr

theorem incr_head : ∀ (a : Nat) (l : List Nat), incr (a :: l) = true → ∀ x ∈ l, a < x
  | _, [], _ => by simp
  | a, b :: l, h => by
    simp only [incr, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact Nat.lt_trans h.1 (incr_head b l h.2 x hx)

theorem incr_tail (a : Nat) (l : List Nat) (h : incr (a :: l) = true) : incr l = true := by
  cases l with
  | nil => rfl
  | cons b l => simp only [incr, Bool.and_eq_true] at h; exact h.2

theorem incr_nodup (enc : α → Nat) : ∀ T : List (Nat × α × List β), incr (T.map (·.1)) = true →
    (∀ r ∈ T, r.1 = enc r.2.1) → (T.map (·.2.1)).Nodup
  | [], _, _ => List.nodup_nil
  | r :: T, h, hc => by
    rw [List.map_cons] at h
    have ih := incr_nodup enc T (incr_tail _ _ h) (fun r' hr' => hc r' (List.mem_cons_of_mem _ hr'))
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hm
    obtain ⟨r', hr', he⟩ := List.mem_map.mp hm
    have := incr_head _ _ h r'.1 (List.mem_map.mpr ⟨r', hr', rfl⟩)
    rw [hc r (List.mem_cons_self ..), hc r' (List.mem_cons_of_mem _ hr'), he] at this
    exact Nat.lt_irrefl _ this

end

end Uniform2752InteriorBandSieveGroup
