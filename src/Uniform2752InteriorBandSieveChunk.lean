import Uniform2752InteriorBandSieveTree

/-!
Columns in code ranges.

One kernel run over the 70K-105K entries of a big column exceeds the memory
limit, so a column is cut into chunks of consecutive key codes `[lo, hi)`,
each with its own key tree and weight tree, checked in its own declaration.
`extra_chunked` adds the chunks back up.
-/

namespace Uniform2752InteriorBandSieveChunk
set_option linter.unusedSectionVars false
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveBinsRef Uniform2752InteriorBandSieveShortRef
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveGroup Uniform2752InteriorBandSieveExtraGroup
open Uniform2752InteriorBandSieveComplete Uniform2752InteriorBandSieveColumns Uniform2752InteriorBandSieveTree

section
variable {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
variable (G : α → List β → Nat) (hG : ∀ k P P', (∀ x, x ∈ P ↔ x ∈ P') → G k P = G k P')

/-- The grouped sum of an entry list. -/
def S (E : List (α × β)) : Nat := ((keysOf E).map fun k => G k (itemsOf E k)).sum

include hG in
theorem S_congr (E E' : List (α × β)) (h : ∀ e, e ∈ E ↔ e ∈ E') : S G E = S G E' :=
  keys_congr E E' h G hG

theorem sum_split {δ : Type} (p : δ → Bool) (f : δ → Nat) (l : List δ) :
    (l.map f).sum = ((l.filter p).map f).sum + ((l.filter fun x => !p x).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p a <;> simp [ih] <;> omega

theorem items_filter (p : α → Bool) (E : List (α × β)) (k : α) (hk : p k = true) (x : β) :
    x ∈ itemsOf (E.filter fun e => p e.1) k ↔ x ∈ itemsOf E k := by
  simp only [itemsOf, mem_dedup, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨e, ⟨⟨he, _⟩, hek⟩, rfl⟩
    exact ⟨e, ⟨he, hek⟩, rfl⟩
  · rintro ⟨e, ⟨he, hek⟩, rfl⟩
    exact ⟨e, ⟨⟨he, by rw [hek]; exact hk⟩, hek⟩, rfl⟩

theorem keys_filter (p : α → Bool) (E : List (α × β)) (k : α) :
    k ∈ keysOf (E.filter fun e => p e.1) ↔ k ∈ (keysOf E).filter p := by
  simp only [keysOf, mem_dedup, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, hp⟩, rfl⟩
    exact ⟨⟨e, he, rfl⟩, hp⟩
  · rintro ⟨⟨e, he, rfl⟩, hp⟩
    exact ⟨e, ⟨he, hp⟩, rfl⟩

theorem nodup_filter' {δ : Type} (p : δ → Bool) (l : List δ) (h : l.Nodup) : (l.filter p).Nodup :=
  h.sublist List.filter_sublist

include hG in
theorem S_filter (p : α → Bool) (E : List (α × β)) :
    S G (E.filter fun e => p e.1) = (((keysOf E).filter p).map fun k => G k (itemsOf E k)).sum := by
  unfold S
  rw [sum_nodup_eq (fun k => G k (itemsOf (E.filter fun e => p e.1) k)) _ _ (nodup_keysOf _)
    (nodup_filter' p _ (nodup_keysOf E)) (keys_filter p E)]
  refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
  exact hG _ _ _ (items_filter p E k (List.mem_filter.mp hk).2)

include hG in
theorem S_split (p : α → Bool) (E : List (α × β)) :
    S G E = S G (E.filter fun e => p e.1) + S G (E.filter fun e => !p e.1) := by
  rw [S_filter G hG p E, S_filter G hG (fun k => !p k) E]
  exact sum_split p _ _

end

/-! ## Chains of code ranges -/

/-- A chunk: code range `[lo, hi)`, key tree, weight tree. -/
abbrev Chunk := Nat × Nat × KT CKey Profile × AT

def chainOK : Nat → List Chunk → Bool
  | _, [] => true
  | v, ch :: rest => ch.1 == v && decide (ch.1 < ch.2.1) && chainOK ch.2.1 rest

def topFrom : Nat → List Chunk → Nat
  | v, [] => v
  | _, ch :: rest => topFrom ch.2.1 rest

theorem chain_lo : ∀ (Ch : List Chunk) (v : Nat), chainOK v Ch = true → ∀ ch ∈ Ch, v ≤ ch.1
  | [], _, _, ch, h => absurd h List.not_mem_nil
  | c :: rest, v, h, ch, hch => by
    simp only [chainOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hch with rfl | hch
    · exact Nat.le_of_eq h.1.1.symm
    · have := chain_lo rest _ h.2 ch hch
      omega

/-- The entries of a column in a code range. -/
noncomputable def chunkE (col lo hi : Nat) : List (BinKey × Profile) :=
  (entriesL col).filter fun e => decide (lo ≤ encK e.1) && decide (encK e.1 < hi)

section
variable (G : BinKey → List Profile → Nat) (hG : ∀ k P P', (∀ x, x ∈ P ↔ x ∈ P') → G k P = G k P')

include hG in
theorem S_chunks (col : Nat) : ∀ (Ch : List Chunk) (v : Nat) (E : List (BinKey × Profile)),
    (∀ e, e ∈ E ↔ e ∈ entriesL col ∧ v ≤ encK e.1) → chainOK v Ch = true →
    (∀ e ∈ entriesL col, encK e.1 < topFrom v Ch) →
    S G E = (Ch.map fun ch => S G (chunkE col ch.1 ch.2.1)).sum
  | [], v, E, hE, _, htop => by
    have : E = [] := by
      cases E with
      | nil => rfl
      | cons e E =>
        have := (hE e).mp (List.mem_cons_self ..)
        have := htop e this.1
        simp only [topFrom] at this
        omega
    subst this
    rfl
  | ch :: rest, v, E, hE, hc, htop => by
    simp only [chainOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨hv, hlt⟩, hrest⟩ := hc
    rw [S_split G hG (fun k => decide (encK k < ch.2.1)) E, List.map_cons, List.sum_cons]
    congr 1
    · apply S_congr G hG
      intro e
      simp only [List.mem_filter, chunkE, hE, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨he, hve⟩, hh⟩
        exact ⟨he, hv ▸ hve, hh⟩
      · rintro ⟨he, hl, hh⟩
        exact ⟨⟨he, hv ▸ hl⟩, hh⟩
    · rw [S_chunks col rest ch.2.1 _ ?_ hrest htop]
      intro e
      simp only [List.mem_filter, hE, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
      constructor
      · rintro ⟨⟨he, _⟩, hh⟩
        exact ⟨he, hh⟩
      · rintro ⟨he, hh⟩
        exact ⟨⟨he, by omega⟩, hh⟩

end

/-- The checks of one chunk. -/
def ChunkOK (col : Nat) (gP : Nat → List Profile) (gL : Nat → Nat) (ch : Chunk) : Prop :=
  doneRun (run encK gP (prime gP (ktOf col ch.2.2.1)) (chunkE col ch.1 ch.2.1)) = true ∧
  (leaves ch.2.2.1).all (fun x => !(gP x.2.1).isEmpty) = true ∧
  incr ((leaves ch.2.2.1).map fun x => encK (bk col x.1)) = true ∧
  (leaves ch.2.2.1).all (fun x => x.1.2.1.length == gL x.2.1) = true ∧
  ch.2.2.2.zero.run ((leaves ch.2.2.1).map fun x => (x.2.1, x.1.2.2.2 * x.1.2.2.1)) = some ch.2.2.2

theorem chunk_sum (col : Nat) (gP : Nat → List Profile) (gL : Nat → Nat) (ch : Chunk) (h : ChunkOK col gP gL ch)
    (q r : Nat) (caps : List Nat) (i hh : Nat) :
    S (G q r caps i hh) (chunkE col ch.1 ch.2.1) =
      (ch.2.2.2.wl.map fun x => x.2 * Mg q r caps i hh (gL x.1) (gP x.1)).sum := by
  obtain ⟨hrun, hne, hinc, hl, hW⟩ := h
  cases hr : run encK gP (prime gP (ktOf col ch.2.2.1)) (chunkE col ch.1 ch.2.1) with
  | none => rw [hr] at hrun; exact absurd hrun (by simp [doneRun])
  | some t' =>
    rw [hr] at hrun
    unfold S
    rw [tree_sum encK gP _ (ktOf col ch.2.2.1) t' hr hrun
      (by rw [leaves_ktOf, List.all_map]; exact hne)
      (by rw [leaves_ktOf, List.map_map]; exact hinc) _ (G_congr q r caps i hh)]
    rw [← acc_sum (fun g => Mg q r caps i hh (gL g) (gP g)) _ ch.2.2.2 hW, leaves_ktOf, List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    have hlen : x.1.2.1.length = gL x.2.1 := by
      have := List.all_eq_true.mp hl x hx
      simpa using this
    simp only [Function.comp, G_Mg, bk, hlen]

theorem extra_chunked (col : Nat) (gP : Nat → List Profile) (gL : Nat → Nat) (Ch : List Chunk)
    (hchain : chainOK 0 Ch = true)
    (htop : (entriesL col).all (fun e => decide (encK e.1 < topFrom 0 Ch)) = true)
    (hc : ∀ ch ∈ Ch, ChunkOK col gP gL ch)
    (q r : Nat) (caps : List Nat) (i h : Nat) :
    extraRef q r caps i h col =
      (Ch.map fun ch => (ch.2.2.2.wl.map fun x => x.2 * Mg q r caps i h (gL x.1) (gP x.1)).sum).sum := by
  rw [extra_split, keys_congr _ _ (entries_cols col) _ fun k P P' => G_congr q r caps i h k P P']
  have e1 := S_chunks (G q r caps i h) (G_congr q r caps i h) col Ch 0 (entriesL col)
    (fun e => ⟨fun he => ⟨he, Nat.zero_le _⟩, fun he => he.1⟩) hchain
    (fun e he => by simpa using List.all_eq_true.mp htop e he)
  unfold S at e1
  rw [e1]
  exact congrArg List.sum (List.map_congr_left fun ch hch => chunk_sum col gP gL ch (hc ch hch) q r caps i h)

end Uniform2752InteriorBandSieveChunk
