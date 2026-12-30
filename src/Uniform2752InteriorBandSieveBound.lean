import Uniform2752InteriorBandSieveChunk

/-!
The column tables as upper bounds, checked piece by piece.

The exact check (`extra_chunked`) runs one key tree over all the entries of a column,
which the kernel cannot hold for the big columns.  The sieve value is consumed only as
an upper bound, so here the table is only shown to bound `extraRef` from above:

* `G_mono`: the weight of a key only grows with its profile list (`mxOf` is a maximum).
* `sum_le_cover`: if every entry has a literal row with its key and its profile, the
  grouped sum is at most the sum over the rows (rows need not be distinct).
* `lookupK`: a stateless search of a column tree for one entry.
* `pieceE`, `mem_entriesL`: the entries of a column are those of the 44 pieces, so the
  cover is checked one piece at a time (`PieceOK`), each piece in its own declaration.
* `ChunkW`, `extra_le`: `extraRef ≤` the weighted group sum of the column's chunks.
-/

namespace Uniform2752InteriorBandSieveBound
set_option linter.unusedSectionVars false
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveBinsRef Uniform2752InteriorBandSieveShortRef
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveGroup Uniform2752InteriorBandSieveExtraGroup
open Uniform2752InteriorBandSieveComplete Uniform2752InteriorBandSieveColumns Uniform2752InteriorBandSieveTree
open Uniform2752InteriorBandSieveChunk Uniform2752InteriorBandSieveSetsData Uniform2752InteriorBandSieveProfileA
open Uniform2752InteriorBandSieveChains

/-! ## Monotone weights -/

theorem le_foldl_max {δ : Type} (g : δ → Nat) : ∀ (l : List δ) (a : Nat) (x : δ), x ∈ l →
    g x ≤ (l.map g).foldl max a
  | [], _, _, h => absurd h List.not_mem_nil
  | y :: l, a, x, h => by
    rw [List.map_cons, List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · have : ∀ (l : List δ) (b : Nat), b ≤ (l.map g).foldl max b := by
        intro l
        induction l with
        | nil => intro b; exact Nat.le_refl _
        | cons z l ih => intro b; rw [List.map_cons, List.foldl_cons]; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
      exact Nat.le_trans (Nat.le_max_right a (g x)) (this l _)
    · exact le_foldl_max g l _ x h

theorem foldl_max_mono {δ : Type} (g : δ → Nat) (l l' : List δ) (h : ∀ x ∈ l, x ∈ l') :
    (l.map g).foldl max 0 ≤ (l'.map g).foldl max 0 := by
  rw [foldl_max_le]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Nat.zero_le, true_and]
  exact fun x hx => le_foldl_max g l' 0 x (h x hx)

theorem mxOf_mono (q r i : Nat) (m m' : List (Nat × Nat × Int)) (h : ∀ x ∈ m, x ∈ m') (l : Nat) :
    (mxOf q r i m).getD l 0 ≤ (mxOf q r i m').getD l 0 := by
  rw [mxOf_getD, mxOf_getD]
  split
  · exact foldl_max_mono _ m m' h
  · exact Nat.le_refl _

theorem G_mono (q r : Nat) (caps : List Nat) (i h : Nat) (k : BinKey) (P P' : List Profile)
    (hP : ∀ x ∈ P, x ∈ P') : G q r caps i h k P ≤ G q r caps i h k P' := by
  unfold G
  split
  · split
    · apply Nat.mul_le_mul_left
      apply mxOf_mono
      intro x hx
      rw [mem_dedup, List.mem_map] at hx ⊢
      obtain ⟨y, hy, e⟩ := hx
      exact ⟨y, hP y hy, e⟩
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-! ## Grouped sums under a cover -/

section
variable {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]

theorem sum_ite_nodup (g : Nat) (p : α → Prop) [DecidablePred p] :
    ∀ (K : List α), K.Nodup → (∀ k ∈ K, ∀ k' ∈ K, p k → p k' → k = k') →
      (K.map fun k => if p k then g else 0).sum ≤ g
  | [], _, _ => Nat.zero_le _
  | k :: K, hn, hu => by
    rw [List.map_cons, List.sum_cons]
    have hn' := List.nodup_cons.mp hn
    by_cases hk : p k
    · have z : (K.map fun k => if p k then g else 0) = K.map fun _ => 0 := by
        apply List.map_congr_left
        intro k' hk'
        have : ¬ p k' := fun hp => hn'.1 (hu k (List.mem_cons_self ..) k' (List.mem_cons_of_mem _ hk') hk hp ▸ hk')
        rw [if_neg this]
      have z0 : ∀ L : List α, (L.map fun _ => (0:Nat)).sum = 0 := by
        intro L; induction L with
        | nil => rfl
        | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih]
      rw [if_pos hk, z, z0]
      exact Nat.le_refl _
    · rw [if_neg hk, Nat.zero_add]
      exact sum_ite_nodup g p K hn'.2 fun a ha b hb => hu a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)

theorem sum_comm_list {δ ε : Type} (f : δ → ε → Nat) : ∀ (K : List δ) (T : List ε),
    (K.map fun k => (T.map fun x => f k x).sum).sum = (T.map fun x => (K.map fun k => f k x).sum).sum
  | [], T => by
    induction T with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl
  | k :: K, T => by
    rw [List.map_cons, List.sum_cons, sum_comm_list f K T]
    induction T with
    | nil => simp
    | cons x T ih =>
      simp only [List.map_cons, List.sum_cons, List.map_cons] at ih ⊢
      omega

theorem sum_le_map {δ : Type} (f g : δ → Nat) : ∀ (l : List δ), (∀ x ∈ l, f x ≤ g x) →
    (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (h x (List.mem_cons_self ..))
      (sum_le_map f g l fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem le_sum_mem {δ : Type} (f : δ → Nat) : ∀ (l : List δ) (x : δ), x ∈ l → f x ≤ (l.map f).sum
  | [], _, h => absurd h List.not_mem_nil
  | y :: l, x, h => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (le_sum_mem f l x h) (Nat.le_add_left _ _)

/-- The grouped sum is at most the sum over covering rows: `row k` is a row of `T` with
key `k` holding every item of `k`. -/
theorem sum_le_cover (G : α → List β → Nat) (hG : ∀ k P P', (∀ x ∈ P, x ∈ P') → G k P ≤ G k P')
    (E : List (α × β)) (T : List (α × List β)) (row : α → α × List β)
    (hr : ∀ e ∈ E, row e.1 ∈ T ∧ (row e.1).1 = e.1 ∧ e.2 ∈ (row e.1).2) :
    ((keysOf E).map fun k => G k (itemsOf E k)).sum ≤ (T.map fun x => G x.1 x.2).sum := by
  classical
  have step1 : ∀ k ∈ keysOf E, G k (itemsOf E k) ≤
      (T.map fun x => if x.1 = k then G x.1 x.2 else 0).sum := by
    intro k hk
    rw [keysOf, mem_dedup, List.mem_map] at hk
    obtain ⟨e0, he0, rfl⟩ := hk
    obtain ⟨hT, h1, _⟩ := hr e0 he0
    have sub : ∀ y ∈ itemsOf E e0.1, y ∈ (row e0.1).2 := by
      intro y hy
      rw [itemsOf, mem_dedup, List.mem_map] at hy
      obtain ⟨e, he, rfl⟩ := hy
      rw [List.mem_filter, beq_iff_eq] at he
      have := (hr e he.1).2.2
      rw [he.2] at this
      exact this
    calc G e0.1 (itemsOf E e0.1) ≤ G e0.1 (row e0.1).2 := hG _ _ _ sub
      _ = (fun x : α × List β => if x.1 = e0.1 then G x.1 x.2 else 0) (row e0.1) := by
          show _ = if (row e0.1).1 = e0.1 then G (row e0.1).1 (row e0.1).2 else 0
          rw [if_pos h1, h1]
      _ ≤ _ := le_sum_mem (fun x : α × List β => if x.1 = e0.1 then G x.1 x.2 else 0) T _ hT
  calc ((keysOf E).map fun k => G k (itemsOf E k)).sum
      ≤ ((keysOf E).map fun k => (T.map fun x => if x.1 = k then G x.1 x.2 else 0).sum).sum :=
        sum_le_map _ _ _ step1
    _ = (T.map fun x => ((keysOf E).map fun k => if x.1 = k then G x.1 x.2 else 0).sum).sum :=
        sum_comm_list (fun (k : α) (x : α × List β) => if x.1 = k then G x.1 x.2 else 0) _ _
    _ ≤ (T.map fun x => G x.1 x.2).sum :=
        sum_le_map _ _ _ fun x _ => sum_ite_nodup (G x.1 x.2) (fun k => x.1 = k) _ (nodup_keysOf E)
          fun a _ b _ ha hb => ha.symm.trans hb

end

/-! ## Stateless lookup in the column trees -/

/-- The column-free part of a key. -/
def ck (k : BinKey) : CKey := (k.1, k.2.1, k.2.2.1, k.2.2.2.2)

theorem bk_ck (k : BinKey) : bk k.2.2.2.1 (ck k) = k := rfl

/-- Fast equalities through `Nat.beq`. -/
def nlBeq : List Nat → List Nat → Bool
  | [], [] => true
  | a :: l, b :: m => Nat.beq a b && nlBeq l m
  | _, _ => false

theorem nlBeq_eq : ∀ l m : List Nat, nlBeq l m = true → l = m
  | [], [], _ => rfl
  | a :: l, b :: m, h => by
    simp only [nlBeq, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, nlBeq_eq l m h.2]
  | [], _ :: _, h => by simp [nlBeq] at h
  | _ :: _, [], h => by simp [nlBeq] at h

def ckBeq (a b : CKey) : Bool :=
  nlBeq a.1 b.1 && nlBeq a.2.1 b.2.1 && Nat.beq a.2.2.1 b.2.2.1 && Nat.beq a.2.2.2 b.2.2.2

theorem ckBeq_eq (a b : CKey) (h : ckBeq a b = true) : a = b := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp only [ckBeq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rw [nlBeq_eq _ _ h1, nlBeq_eq _ _ h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4]

def pBeq (a b : Profile) : Bool :=
  Nat.beq a.1 b.1 && Nat.beq a.2.1 b.2.1 && Nat.beq a.2.2.1 b.2.2.1 && nlBeq a.2.2.2 b.2.2.2

theorem pBeq_eq (a b : Profile) (h : pBeq a b = true) : a = b := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp only [pBeq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3, nlBeq_eq _ _ h4]

def memP (P : List Profile) (p : Profile) : Bool := P.any fun x => pBeq x p

theorem memP_mem (P : List Profile) (p : Profile) (h : memP P p = true) : p ∈ P := by
  unfold memP at h
  obtain ⟨x, hx, e⟩ := List.any_eq_true.mp h
  rw [← pBeq_eq x p e]; exact hx

def findT (k : CKey) (code : Nat) : KT CKey Profile → Option KLeaf
  | .bucket L => L.find? fun x => ckBeq x.1 k
  | .node piv l r => if Nat.blt code piv then findT k code l else findT k code r

theorem findT_mem (k : CKey) (code : Nat) : ∀ (t : KT CKey Profile) (x : KLeaf), findT k code t = some x →
    x ∈ leaves t ∧ x.1 = k
  | .bucket L, x, h => by
    simp only [findT] at h
    exact ⟨List.mem_of_find?_eq_some h, ckBeq_eq _ _ (List.find?_some (p := fun x : KLeaf => ckBeq x.1 k) h)⟩
  | .node piv l r, x, h => by
    simp only [findT] at h
    split at h
    · obtain ⟨a, b⟩ := findT_mem k code l x h
      exact ⟨by simp only [leaves]; exact List.mem_append_left _ a, b⟩
    · obtain ⟨a, b⟩ := findT_mem k code r x h
      exact ⟨by simp only [leaves]; exact List.mem_append_right _ a, b⟩

/-- The chunk whose code range holds `code`. -/
def findCh (k : CKey) (code : Nat) : List Chunk → Option KLeaf
  | [] => none
  | ch :: Ch => if Nat.blt code ch.2.1 then findT k code ch.2.2.1 else findCh k code Ch

/-- All leaves of a column's chunks. -/
def allLeaves (Ch : List Chunk) : List KLeaf := Ch.flatMap fun ch => leaves ch.2.2.1

theorem findCh_mem (k : CKey) (code : Nat) : ∀ (Ch : List Chunk) (x : KLeaf), findCh k code Ch = some x →
    x ∈ allLeaves Ch ∧ x.1 = k
  | [], x, h => by simp [findCh] at h
  | ch :: Ch, x, h => by
    simp only [findCh] at h
    unfold allLeaves
    rw [List.flatMap_cons]
    split at h
    · obtain ⟨a, b⟩ := findT_mem k code _ _ h
      exact ⟨List.mem_append_left _ a, b⟩
    · obtain ⟨a, b⟩ := findCh_mem k code Ch x h
      exact ⟨List.mem_append_right _ a, b⟩

/-- The check of one entry of column `col`. -/
def okE (col : Nat) (gP : Nat → List Profile) (Ch : List Chunk) (e : BinKey × Profile) : Bool :=
  Nat.beq e.1.2.2.2.1 col &&
    match findCh (ck e.1) (encK e.1) Ch with
    | some x => memP (gP x.2.1) e.2
    | none => false

/-- The row found for a key. -/
def rowOf (col : Nat) (gP : Nat → List Profile) (Ch : List Chunk) (k : BinKey) : BinKey × List Profile :=
  match findCh (ck k) (encK k) Ch with
  | some x => (bk col x.1, gP x.2.1)
  | none => (k, [])

theorem okE_row (col : Nat) (gP : Nat → List Profile) (Ch : List Chunk) (e : BinKey × Profile)
    (h : okE col gP Ch e = true) :
    rowOf col gP Ch e.1 ∈ (allLeaves Ch).map (fun x => (bk col x.1, gP x.2.1)) ∧
      (rowOf col gP Ch e.1).1 = e.1 ∧ e.2 ∈ (rowOf col gP Ch e.1).2 := by
  unfold okE at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hc, h⟩ := h
  replace hc := Nat.eq_of_beq_eq_true hc
  unfold rowOf
  split at h
  · rename_i x hx
    obtain ⟨a, b⟩ := findCh_mem _ _ Ch x hx
    refine ⟨List.mem_map.mpr ⟨x, a, rfl⟩, ?_, ?_⟩
    · show bk col x.1 = e.1
      rw [b, ← hc]; exact bk_ck e.1
    · exact memP_mem _ _ h
  · exact absurd h (by simp)

/-! ## Pieces -/

/-- The entries of column `c` from a list of `(set, profile)` pairs. -/
noncomputable def sliceE (c : Nat) (u : List (List Nat × Profile)) : List (BinKey × Profile) :=
  (u.filter fun y => !(y.2.1 == 3 && y.2.2.1 == 0)).flatMap fun y =>
    (deleteA arcsL y.1).map fun r => ((r.1, r.2.1, r.2.2, c, feeOfA arcsL y.1), y.2)

/-- The entries of column `c` from one piece. -/
noncomputable def pieceE (x : List (List Nat) × List (List (List Nat × Profile))) (c : Nat) :
    List (BinKey × Profile) := sliceE c (x.2.getD c [])

theorem all_split (c : Nat) (P : BinKey × Profile → Bool) (l : List (List Nat × Profile)) (n : Nat)
    (h1 : (sliceE c (l.take n)).all P = true) (h2 : (sliceE c (l.drop n)).all P = true) :
    (sliceE c l).all P = true := by
  rw [← List.take_append_drop n l]
  unfold sliceE at *
  rw [List.filter_append, List.flatMap_append, List.all_append, h1, h2]
  rfl

theorem lt_cases (P : Nat → Prop) (n : Nat) (h : P n) (hr : ∀ c < n, P c) : ∀ c < n + 1, P c := by
  intro c hc
  rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | rfl
  · exact hr c hc
  · exact h

theorem lt_zero (P : Nat → Prop) : ∀ c < 0, P c := fun c hc => absurd hc (Nat.not_lt_zero c)

theorem mem_entriesL (c : Nat) (e : BinKey × Profile) (h : e ∈ entriesL c) :
    ∃ x ∈ pieces, e ∈ pieceE x c := by
  unfold entriesL pairsAt at h
  unfold pieceE sliceE
  simp only [List.mem_flatMap, List.mem_filter] at h ⊢
  obtain ⟨y, ⟨⟨x, hx, hy⟩, hf⟩, he⟩ := h
  exact ⟨x, hx, y, ⟨hy, hf⟩, he⟩

theorem pieceE_len (x : List (List Nat) × List (List (List Nat × Profile))) (c : Nat)
    (e : BinKey × Profile) (h : e ∈ pieceE x c) : c < x.2.length := by
  refine Nat.lt_of_not_le fun hc => ?_
  unfold pieceE sliceE at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hc] at h
  simp at h

/-- The check of one piece against the columns' chunks. -/
noncomputable def PieceOK (ChOf : Nat → List Chunk) (gP : Nat → List Profile)
    (x : List (List Nat) × List (List (List Nat × Profile))) : Bool :=
  (List.range x.2.length).all fun c => (pieceE x c).all (okE c gP (ChOf c))

theorem pieceOK_of (ChOf : Nat → List Chunk) (gP : Nat → List Profile)
    (x : List (List Nat) × List (List (List Nat × Profile))) (n : Nat) (hl : x.2.length = n)
    (h : ∀ c < n, (pieceE x c).all (okE c gP (ChOf c)) = true) : PieceOK ChOf gP x = true := by
  unfold PieceOK
  rw [List.all_eq_true]
  intro c hc
  exact h c (hl ▸ List.mem_range.mp hc)

theorem okE_of_pieces (ChOf : Nat → List Chunk) (gP : Nat → List Profile)
    (hp : ∀ x ∈ pieces, PieceOK ChOf gP x = true) (c : Nat) (e : BinKey × Profile) (he : e ∈ entriesL c) :
    okE c gP (ChOf c) e = true := by
  obtain ⟨x, hx, hex⟩ := mem_entriesL c e he
  have := hp x hx
  unfold PieceOK at this
  rw [List.all_eq_true] at this
  have := this c (List.mem_range.mpr (pieceE_len x c e hex))
  exact List.all_eq_true.mp this e hex

/-! ## The bound of a column -/

/-- The literal checks of one chunk: key lengths and weights. -/
def ChunkW (gL : Nat → Nat) (ch : Chunk) : Prop :=
  (leaves ch.2.2.1).all (fun x => x.1.2.1.length == gL x.2.1) = true ∧
  ch.2.2.2.zero.run ((leaves ch.2.2.1).map fun x => (x.2.1, x.1.2.2.2 * x.1.2.2.1)) = some ch.2.2.2

theorem chunkW_sum (col : Nat) (gP : Nat → List Profile) (gL : Nat → Nat) (ch : Chunk) (h : ChunkW gL ch)
    (q r : Nat) (caps : List Nat) (i hh : Nat) :
    ((leaves ch.2.2.1).map fun x => G q r caps i hh (bk col x.1) (gP x.2.1)).sum =
      (ch.2.2.2.wl.map fun x => x.2 * Mg q r caps i hh (gL x.1) (gP x.1)).sum := by
  obtain ⟨hl, hW⟩ := h
  rw [← acc_sum (fun g => Mg q r caps i hh (gL g) (gP g)) _ ch.2.2.2 hW, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  have hlen : x.1.2.1.length = gL x.2.1 := by
    have := List.all_eq_true.mp hl x hx
    simpa using this
  simp only [Function.comp, G_Mg, bk, hlen]

theorem sum_flatMap_chunks (f : KLeaf → Nat) (F : Chunk → Nat) :
    ∀ Ch : List Chunk, (∀ ch ∈ Ch, ((leaves ch.2.2.1).map f).sum = F ch) →
      ((allLeaves Ch).map f).sum = (Ch.map F).sum
  | [], _ => rfl
  | ch :: Ch, hF => by
    have e := sum_flatMap_chunks f F Ch fun c hc => hF c (List.mem_cons_of_mem _ hc)
    unfold allLeaves at e ⊢
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      hF ch (List.mem_cons_self ..), e]

/-- **The column bound.** -/
theorem extra_le (ChOf : Nat → List Chunk) (gP : Nat → List Profile) (gL : Nat → Nat)
    (hp : ∀ x ∈ pieces, PieceOK ChOf gP x = true) (col : Nat) (hw : ∀ ch ∈ ChOf col, ChunkW gL ch)
    (q r : Nat) (caps : List Nat) (i h : Nat) :
    extraRef q r caps i h col ≤
      ((ChOf col).map fun ch => (ch.2.2.2.wl.map fun x => x.2 * Mg q r caps i h (gL x.1) (gP x.1)).sum).sum := by
  rw [extra_split, keys_congr _ _ (entries_cols col) _ fun k P P' => G_congr q r caps i h k P P']
  have cover := sum_le_cover (G q r caps i h) (fun k P P' hP => G_mono q r caps i h k P P' hP) (entriesL col)
    ((allLeaves (ChOf col)).map fun x => (bk col x.1, gP x.2.1)) (rowOf col gP (ChOf col))
    (fun e he => okE_row col gP _ e (okE_of_pieces ChOf gP hp col e he))
  refine Nat.le_trans cover (Nat.le_of_eq ?_)
  rw [List.map_map]
  exact sum_flatMap_chunks (fun x => G q r caps i h (bk col x.1) (gP x.2.1))
    (fun ch => (ch.2.2.2.wl.map fun x => x.2 * Mg q r caps i h (gL x.1) (gP x.1)).sum) (ChOf col)
    fun ch hc => chunkW_sum col gP gL ch (hw ch hc) q r caps i h

end Uniform2752InteriorBandSieveBound
