import Alias29ColumnContest

/-!
# A swap coupling between a hash table and position tapes

Statement. Fix a finite table domain `D`, a node classifier `node : Query → Option ι` and caps
`cap : ι → ℕ`. Positions are `Pos cap = Σ i, Fin (cap i)`. For a program `p`, run it on the
table `t` (answers `tab D t`, 0 off `D`). Its distinct queries in order of first use are
`hist (tab D t) p []`. The fresh query `q` after the fresh queries `A` gets the slot
`slot D node cap A q`: if `q ∈ D` and `node q = some i`, the number of earlier fresh `D`-queries
of node `i`, when that is below `cap i`.

* `equiv D node cap p` is a bijection of `(D → BitVec 256) × (Pos cap → BitVec 256)`.
* `fed`: under `t = (equiv.symm ω).1`, every fresh query with a slot `x` is answered `ω.2 x`.
* `unfed`: every fresh `D`-query without a slot is answered from `ω.1`.

So the k-th fresh query of node `i` reads tape position `⟨i, k⟩` of `ω`, for any program,
adaptive or not; repeated queries keep their first answer. Nothing about probabilities is used:
`equiv` is a bijection of a finite set.
-/

namespace Alias29.Swap
open ShrincsGolf OracleComp Alias29.Contest
set_option autoImplicit false

variable {ι : Type} [DecidableEq ι] (D : Finset Query) (node : Query → Option ι) (cap : ι → ℕ)

abbrev Pos := (i : ι) × Fin (cap i)

/-- The table as a hash: 0 off `D`. -/
def tab (t : D → BitVec 256) (q : Query) : BitVec 256 := if h : q ∈ D then t ⟨q, h⟩ else 0

/-- Earlier fresh `D`-queries of node `i`. -/
def count (i : ι) (seen : List Query) : ℕ :=
  seen.countP fun r => decide (r ∈ D ∧ node r = some i)

/-- The tape position of a fresh query after the fresh queries `seen`. -/
def slot (seen : List Query) (q : Query) : Option (Pos cap) :=
  if q ∈ D then
    match node q with
    | some i => if h : count D node i seen < cap i then some ⟨i, ⟨_, h⟩⟩ else none
    | none => none
  else none

/-- The distinct queries of a run on `h`, in order of first use, after `s`. -/
def hist (h : Hash) {α : Type} : OracleComp HashSpec α → List Query → List Query :=
  OracleComp.construct (fun _ s => s) fun q _ next s =>
    next (h q) (if q ∈ s then s else s ++ [q])

/-- Each query with its slot, given the queries before it. -/
def withSlots : List Query → List Query → List (Query × Option (Pos cap))
  | _, [] => []
  | seen, q :: rest => (q, slot D node cap seen q) :: withSlots (seen ++ [q]) rest

variable {D node cap}

/-! ### Slots -/

theorem slot_spec {seen : List Query} {q : Query} {x : Pos cap}
    (e : slot D node cap seen q = some x) :
    q ∈ D ∧ node q = some x.1 ∧ x.2.val = count D node x.1 seen := by
  unfold slot at e
  split_ifs at e with hq
  split at e
  · rename_i i hi
    split_ifs at e with hc
    cases e
    exact ⟨hq, hi, rfl⟩
  · cases e

theorem count_append (i : ι) (s r : List Query) :
    count D node i (s ++ r) = count D node i s + count D node i r := by
  simp [count, List.countP_append]

theorem count_single {i : ι} {q : Query} (hq : q ∈ D) (hi : node q = some i) :
    count D node i [q] = 1 := by
  simp [count, hq, hi]

theorem withSlots_fst : ∀ (s L : List Query), (withSlots D node cap s L).map Prod.fst = L
  | _, [] => rfl
  | s, q :: rest => by simp [withSlots, withSlots_fst (s ++ [q]) rest]

theorem withSlots_append : ∀ (s A B : List Query),
    withSlots D node cap s (A ++ B) = withSlots D node cap s A ++ withSlots D node cap (s ++ A) B
  | s, [], B => by simp [withSlots]
  | s, a :: A, B => by
    simp only [List.cons_append, withSlots, withSlots_append (s ++ [a]) A B, List.append_assoc,
      List.nil_append]

theorem find_fst {s A B : List Query} {q : Query} (hA : q ∉ A) :
    (withSlots D node cap s (A ++ q :: B)).find? (fun e => e.1 == q) =
      some (q, slot D node cap (s ++ A) q) := by
  rw [withSlots_append, List.find?_append]
  have none : (withSlots D node cap s A).find? (fun e => e.1 == q) = none := by
    rw [List.find?_eq_none]
    intro e he
    have : e.1 ∈ A := by
      rw [← withSlots_fst (D := D) (node := node) (cap := cap) s A]
      exact List.mem_map_of_mem he
    simp only [beq_iff_eq]
    exact fun h => hA (h ▸ this)
  rw [none, Option.none_or]
  simp [withSlots]

theorem slot_ge : ∀ (s L : List Query) (e : Query × Option (Pos cap)),
    e ∈ withSlots D node cap s L → ∀ x : Pos cap, e.2 = some x →
      count D node x.1 s ≤ x.2.val
  | _, [], _, he, _, _ => absurd he List.not_mem_nil
  | s, q :: rest, e, he, x, hx => by
    simp only [withSlots, List.mem_cons] at he
    rcases he with rfl | he
    · exact (slot_spec hx).2.2.ge
    · have := slot_ge (s ++ [q]) rest e he x hx
      rw [count_append] at this
      omega

theorem slot_unique : ∀ (s L : List Query) (e₁ e₂ : Query × Option (Pos cap)),
    e₁ ∈ withSlots D node cap s L → e₂ ∈ withSlots D node cap s L →
      ∀ x : Pos cap, e₁.2 = some x → e₂.2 = some x → e₁.1 = e₂.1
  | _, [], _, _, h₁, _, _, _, _ => absurd h₁ List.not_mem_nil
  | s, q :: rest, e₁, e₂, h₁, h₂, x, x₁, x₂ => by
    simp only [withSlots, List.mem_cons] at h₁ h₂
    have later (e : Query × Option (Pos cap)) (he : e ∈ withSlots D node cap (s ++ [q]) rest)
        (hx : e.2 = some x) (hq : slot D node cap s q = some x) : False := by
      have g := slot_ge (s ++ [q]) rest e he x hx
      obtain ⟨hD, hn, hc⟩ := slot_spec hq
      rw [count_append, count_single hD hn] at g
      omega
    rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
    · rfl
    · exact (later e₂ h₂ x₂ x₁).elim
    · exact (later e₁ h₁ x₁ x₂).elim
    · exact slot_unique (s ++ [q]) rest e₁ e₂ h₁ h₂ x x₁ x₂

/-! ### Runs -/

variable (h : Hash)

theorem hist_prefix {α : Type} (p : OracleComp HashSpec α) :
    ∀ s : List Query, ∃ r, hist h p s = s ++ r := by
  induction p using OracleComp.inductionOn with
  | pure a => exact fun s => ⟨[], by simp [hist]⟩
  | query_bind q k ih =>
    intro s
    change ∃ r, hist h (k (h q)) (if q ∈ s then s else s ++ [q]) = s ++ r
    split
    · exact ih _ s
    · obtain ⟨r, e⟩ := ih (h q) (s ++ [q])
      exact ⟨[q] ++ r, by rw [e, List.append_assoc]⟩

theorem hist_nodup {α : Type} (p : OracleComp HashSpec α) :
    ∀ s : List Query, s.Nodup → (hist h p s).Nodup := by
  induction p using OracleComp.inductionOn with
  | pure a => exact fun s hs => hs
  | query_bind q k ih =>
    intro s hs
    change (hist h (k (h q)) (if q ∈ s then s else s ++ [q])).Nodup
    split
    · exact ih _ s hs
    · rename_i hq
      exact ih _ _ (List.nodup_append.mpr ⟨hs, List.nodup_singleton q,
        fun a ha b hb e => hq (by rw [List.mem_singleton.mp hb] at e; exact e ▸ ha)⟩)

/-! ### The swap -/

variable (D node cap) in
/-- Swap each slotted query of `L` with its position. -/
def swap (t : D → BitVec 256) (u : Pos cap → BitVec 256) (L : List Query) :
    (D → BitVec 256) × (Pos cap → BitVec 256) :=
  let W := withSlots D node cap [] L
  (fun q => match W.find? (fun e => e.1 == q.1) with
    | some (_, some x) => u x
    | _ => t q,
   fun x => match W.find? (fun e => e.2 == some x) with
    | some (q, _) => tab D t q
    | none => u x)

variable (D node cap) in
/-- The forward map: swap along the run on the table. -/
def fwd {α : Type} (p : OracleComp HashSpec α) (ω : (D → BitVec 256) × (Pos cap → BitVec 256)) :
    (D → BitVec 256) × (Pos cap → BitVec 256) :=
  swap D node cap ω.1 ω.2 (hist (tab D ω.1) p [])

/-- A positioned entry is found by its slot. -/
theorem find_slot {L : List Query} (nd : L.Nodup) {A B : List Query} {q : Query} {x : Pos cap}
    (eL : L = A ++ q :: B) (hx : slot D node cap A q = some x) :
    (withSlots D node cap [] L).find? (fun e => e.2 == some x) = some (q, some x) := by
  have hA : q ∉ A := by
    rw [eL] at nd
    exact fun m => (List.nodup_append.mp nd).2.2 q m q (List.mem_cons_self) rfl
  have f := find_fst (D := D) (node := node) (cap := cap) (s := []) (B := B) hA
  rw [List.nil_append, hx, ← eL] at f
  have mem := List.mem_of_find?_eq_some f
  cases g : (withSlots D node cap [] L).find? (fun e => e.2 == some x) with
  | none =>
    rw [List.find?_eq_none] at g
    exact absurd (by simp) (g _ mem)
  | some e =>
    have me := List.mem_of_find?_eq_some g
    have pe := List.find?_some g
    simp only [beq_iff_eq] at pe
    have := slot_unique [] L e _ me mem x pe rfl
    rw [show e = (e.1, e.2) from rfl, this, pe]

theorem swap_tape (t : D → BitVec 256) (u : Pos cap → BitVec 256) {L : List Query} (nd : L.Nodup)
    {A B : List Query} {q : Query} {x : Pos cap} (eL : L = A ++ q :: B)
    (hx : slot D node cap A q = some x) : (swap D node cap t u L).2 x = tab D t q := by
  simp only [swap, find_slot nd eL hx]

theorem swap_table (t : D → BitVec 256) (u : Pos cap → BitVec 256) {L : List Query}
    (nd : L.Nodup) {A B : List Query} {q : Query} (hq : q ∈ D) (eL : L = A ++ q :: B)
    (hx : slot D node cap A q = none) : (swap D node cap t u L).1 ⟨q, hq⟩ = t ⟨q, hq⟩ := by
  have hA : q ∉ A := by
    rw [eL] at nd
    exact fun m => (List.nodup_append.mp nd).2.2 q m q (List.mem_cons_self) rfl
  have f := find_fst (D := D) (node := node) (cap := cap) (s := []) (B := B) hA
  rw [List.nil_append, hx, ← eL] at f
  simp only [swap, f]

theorem swap_off (t : D → BitVec 256) (u : Pos cap → BitVec 256) (L : List Query) (q : D)
    (hq : q.1 ∉ L) : (swap D node cap t u L).1 q = t q := by
  have : (withSlots D node cap [] L).find? (fun e => e.1 == q.1) = none := by
    rw [List.find?_eq_none]
    intro e he
    have : e.1 ∈ L := by
      rw [← withSlots_fst (D := D) (node := node) (cap := cap) [] L]
      exact List.mem_map_of_mem he
    simp only [beq_iff_eq]
    exact fun h => hq (h ▸ this)
  simp only [swap, this]

theorem swap_unused (t : D → BitVec 256) (u : Pos cap → BitVec 256) (L : List Query)
    (x : Pos cap) (hx : (withSlots D node cap [] L).find? (fun e => e.2 == some x) = none) :
    (swap D node cap t u L).2 x = u x := by
  simp only [swap, hx]

/-! ### The tape run reproduces the table run -/

variable (D node cap) in
/-- The tape answer to a fresh query after the fresh queries `seen`. -/
def tapeAns (ω : (D → BitVec 256) × (Pos cap → BitVec 256)) (seen : List Query) (q : Query) :
    BitVec 256 :=
  match slot D node cap seen q with
  | some x => ω.2 x
  | none => tab D ω.1 q

variable (D node cap) in
/-- The run against the tapes `ω`, with its history of fresh queries and answers. -/
def trun (ω : (D → BitVec 256) × (Pos cap → BitVec 256)) {α : Type} :
    OracleComp HashSpec α → List (Query × BitVec 256) → List (Query × BitVec 256) :=
  OracleComp.construct (fun _ s => s) fun q _ next s =>
    match s.lookup q with
    | some a => next a s
    | none => next (tapeAns D node cap ω (s.map Prod.fst) q)
        (s ++ [(q, tapeAns D node cap ω (s.map Prod.fst) q)])

theorem lookup_of {s : List (Query × BitVec 256)} {f : Query → BitVec 256}
    (hs : ∀ e ∈ s, e.2 = f e.1) {q : Query} (hq : q ∈ s.map Prod.fst) : s.lookup q = some (f q) := by
  induction s with
  | nil => simp at hq
  | cons e s ih =>
    obtain ⟨a, b⟩ := e
    simp only [List.map_cons, List.mem_cons] at hq
    have hb := hs (a, b) List.mem_cons_self
    by_cases e : q = a
    · subst e
      simp only at hb
      simp [List.lookup, hb]
    · have : (q == a) = false := by simpa using e
      simp only [List.lookup, this]
      exact ih (fun e he => hs e (List.mem_cons_of_mem _ he)) (hq.resolve_left e)

theorem lookup_none {s : List (Query × BitVec 256)} {q : Query} (hq : q ∉ s.map Prod.fst) :
    s.lookup q = none := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    obtain ⟨a, b⟩ := e
    simp only [List.map_cons, List.mem_cons, not_or] at hq
    have : (q == a) = false := by simpa using hq.1
    simp only [List.lookup, this]
    exact ih hq.2

theorem key (t : D → BitVec 256) (u : Pos cap → BitVec 256) (L0 : List Query) (nd : L0.Nodup)
    {α : Type} (p : OracleComp HashSpec α) :
    ∀ s : List (Query × BitVec 256), (∀ e ∈ s, e.2 = tab D t e.1) →
      hist (tab D t) p (s.map Prod.fst) = L0 →
      trun D node cap (swap D node cap t u L0) p s = L0.map fun q => (q, tab D t q) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro s hs hL
    change s = L0.map _
    rw [← hL]
    change s = (s.map Prod.fst).map _
    rw [List.map_map]
    conv_lhs => rw [← List.map_id s]
    apply List.map_congr_left
    intro e he
    obtain ⟨a, b⟩ := e
    have hb := hs (a, b) he
    simp only at hb
    show (a, b) = (a, tab D t a)
    rw [hb]
  | query_bind q k ih =>
    intro s hs hL
    change hist (tab D t) (k (tab D t q))
      (if q ∈ s.map Prod.fst then s.map Prod.fst else s.map Prod.fst ++ [q]) = L0 at hL
    change (match s.lookup q with
      | some a => trun D node cap (swap D node cap t u L0) (k a) s
      | none => trun D node cap (swap D node cap t u L0)
          (k (tapeAns D node cap (swap D node cap t u L0) (s.map Prod.fst) q))
          (s ++ [(q, tapeAns D node cap (swap D node cap t u L0) (s.map Prod.fst) q)])) = _
    by_cases hq : q ∈ s.map Prod.fst
    · rw [if_pos hq] at hL
      rw [lookup_of hs hq]
      exact ih _ s hs hL
    · rw [if_neg hq] at hL
      rw [lookup_none hq]
      obtain ⟨r, er⟩ := hist_prefix (tab D t) (k (tab D t q)) (s.map Prod.fst ++ [q])
      have eL : L0 = s.map Prod.fst ++ q :: r := by rw [← hL, er, List.append_assoc]; rfl
      have ans : tapeAns D node cap (swap D node cap t u L0) (s.map Prod.fst) q = tab D t q := by
        unfold tapeAns
        cases hx : slot D node cap (s.map Prod.fst) q with
        | some x => exact swap_tape t u nd eL hx
        | none =>
          change tab D (swap D node cap t u L0).1 q = tab D t q
          unfold tab
          split
          · rename_i hD
            exact swap_table t u nd hD eL hx
          · rfl
      rw [ans]
      refine ih _ (s ++ [(q, tab D t q)]) ?_ ?_
      · intro e he
        rcases List.mem_append.mp he with he | he
        · exact hs e he
        · rw [List.mem_singleton.mp he]
      · rw [List.map_append]
        exact hL

/-! ### The bijection -/

theorem fwd_injective {α : Type} (p : OracleComp HashSpec α) : Function.Injective (fwd D node cap p) := by
  intro ω₁ ω₂ e
  let L₁ := hist (tab D ω₁.1) p []
  let L₂ := hist (tab D ω₂.1) p []
  have n₁ : L₁.Nodup := hist_nodup _ p [] List.nodup_nil
  have n₂ : L₂.Nodup := hist_nodup _ p [] List.nodup_nil
  have k₁ := key (node := node) (cap := cap) ω₁.1 ω₁.2 L₁ n₁ p [] (fun _ h => absurd h List.not_mem_nil) rfl
  have k₂ := key (node := node) (cap := cap) ω₂.1 ω₂.2 L₂ n₂ p [] (fun _ h => absurd h List.not_mem_nil) rfl
  change trun D node cap (fwd D node cap p ω₁) p [] = _ at k₁
  change trun D node cap (fwd D node cap p ω₂) p [] = _ at k₂
  rw [e, k₂] at k₁
  have eL : L₁ = L₂ := by
    have := congrArg (List.map Prod.fst) k₁
    simp only [List.map_map, Function.comp_def, List.map_id'] at this
    exact this.symm
  have eT : ∀ q ∈ L₁, tab D ω₁.1 q = tab D ω₂.1 q := by
    intro q hq
    have m : (q, tab D ω₁.1 q) ∈ L₂.map fun q => (q, tab D ω₂.1 q) := by
      rw [k₁]; exact List.mem_map_of_mem hq
    obtain ⟨r, _, hr⟩ := List.mem_map.mp m
    simp only [Prod.mk.injEq] at hr
    rw [← hr.2, hr.1]
  have f₁ : fwd D node cap p ω₁ = swap D node cap ω₁.1 ω₁.2 L₁ := rfl
  have f₂ : fwd D node cap p ω₂ = swap D node cap ω₂.1 ω₂.2 L₁ := by rw [eL]; rfl
  rw [f₁, f₂] at e
  obtain ⟨t₁, u₁⟩ := ω₁
  obtain ⟨t₂, u₂⟩ := ω₂
  simp only at e eT f₁ f₂ n₁
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  have tq : ∀ q : D, t₁ q = t₂ q := by
    intro q
    by_cases hq : q.1 ∈ L₁
    · have := eT q.1 hq
      simpa [tab, q.2] using this
    · have a := swap_off (node := node) t₁ u₁ L₁ q hq
      have b := swap_off (node := node) t₂ u₂ L₁ q hq
      rw [← a, ← b, e1]
  refine Prod.ext (funext tq) (funext fun x => ?_)
  show u₁ x = u₂ x
  cases g : (withSlots D node cap [] L₁).find? (fun e => e.2 == some x) with
  | none =>
    have a := swap_unused t₁ u₁ L₁ x g
    have b := swap_unused t₂ u₂ L₁ x g
    rw [← a, ← b, e2]
  | some e' =>
    have me := List.mem_of_find?_eq_some g
    have pe := List.find?_some g
    simp only [beq_iff_eq] at pe
    have mq : e'.1 ∈ L₁ := by
      rw [← withSlots_fst (D := D) (node := node) (cap := cap) [] L₁]
      exact List.mem_map_of_mem me
    obtain ⟨A, B, eA⟩ := List.append_of_mem mq
    have hA : e'.1 ∉ A := by
      rw [eA] at n₁
      exact fun m => (List.nodup_append.mp n₁).2.2 _ m _ List.mem_cons_self rfl
    have f := find_fst (D := D) (node := node) (cap := cap) (s := []) (B := B) hA
    rw [List.nil_append, ← eA] at f
    have ms := List.mem_of_find?_eq_some f
    have sl : slot D node cap A e'.1 = some x := by
      have := slot_unique [] L₁ _ _ ms me
      -- both entries have first component e'.1; entries with the same query agree
      have fst_unique : ∀ o₁ o₂, (e'.1, o₁) ∈ withSlots D node cap [] L₁ →
          (e'.1, o₂) ∈ withSlots D node cap [] L₁ → o₁ = o₂ := by
        intro o₁ o₂ h₁ h₂
        have nd' : ((withSlots D node cap [] L₁).map Prod.fst).Nodup := by
          rw [withSlots_fst]; exact n₁
        have := List.inj_on_of_nodup_map nd' h₁ h₂ rfl
        exact (Prod.mk.injEq _ _ _ _ ▸ this).2
      have := fst_unique _ _ ms (by rw [show e' = (e'.1, e'.2) from rfl] at me; exact me)
      rw [this, pe]
    have hD := (slot_spec sl).1
    have a := swap_tape (D := D) (node := node) (cap := cap) t₁ u₁ n₁ eA sl
    have b := swap_tape (D := D) (node := node) (cap := cap) t₂ u₂ n₁ eA sl
    -- the table side of the swap holds the tape values at slotted queries
    have ta : (swap D node cap t₁ u₁ L₁).1 ⟨e'.1, hD⟩ = u₁ x := by
      simp only [swap, f, sl]
    have tb : (swap D node cap t₂ u₂ L₁).1 ⟨e'.1, hD⟩ = u₂ x := by
      simp only [swap, f, sl]
    rw [← ta, ← tb, e1]

theorem fwd_bijective [Fintype ι] {α : Type} (p : OracleComp HashSpec α) :
    Function.Bijective (fwd D node cap p) :=
  ⟨fwd_injective (node := node) (cap := cap) p,
    Finite.injective_iff_surjective.mp (fwd_injective (node := node) (cap := cap) p)⟩

variable (D node cap) in
noncomputable def equiv [Fintype ι] {α : Type} (p : OracleComp HashSpec α) :
    (D → BitVec 256) × (Pos cap → BitVec 256) ≃ (D → BitVec 256) × (Pos cap → BitVec 256) :=
  Equiv.ofBijective (fwd D node cap p) (fwd_bijective (node := node) (cap := cap) p)

/-- Under the coupled table, a fresh query with a slot reads the tape. -/
theorem fed [Fintype ι] {α : Type} (p : OracleComp HashSpec α)
    (ω : (D → BitVec 256) × (Pos cap → BitVec 256)) {A B : List Query} {q : Query} {x : Pos cap}
    (eL : hist (tab D ((equiv D node cap p).symm ω).1) p [] = A ++ q :: B)
    (hx : slot D node cap A q = some x) :
    tab D ((equiv D node cap p).symm ω).1 q = ω.2 x := by
  generalize h0 : (equiv D node cap p).symm ω = ω₀ at eL ⊢
  have e : ω = fwd D node cap p ω₀ := by
    rw [← h0]; exact ((equiv D node cap p).apply_symm_apply ω).symm
  have nd := hist_nodup (tab D ω₀.1) p [] List.nodup_nil
  rw [e]
  exact (swap_tape ω₀.1 ω₀.2 nd eL hx).symm

/-- Under the coupled table, a fresh `D`-query without a slot reads `ω.1`. -/
theorem unfed [Fintype ι] {α : Type} (p : OracleComp HashSpec α)
    (ω : (D → BitVec 256) × (Pos cap → BitVec 256)) {A B : List Query} {q : Query} (hq : q ∈ D)
    (eL : hist (tab D ((equiv D node cap p).symm ω).1) p [] = A ++ q :: B)
    (hx : slot D node cap A q = none) :
    tab D ((equiv D node cap p).symm ω).1 q = ω.1 ⟨q, hq⟩ := by
  generalize h0 : (equiv D node cap p).symm ω = ω₀ at eL ⊢
  have e : ω = fwd D node cap p ω₀ := by
    rw [← h0]; exact ((equiv D node cap p).apply_symm_apply ω).symm
  have nd := hist_nodup (tab D ω₀.1) p [] List.nodup_nil
  rw [e]
  simp only [tab, dif_pos hq]
  exact (swap_table ω₀.1 ω₀.2 nd hq eL hx).symm

theorem extend_tab (t : D → BitVec 256) : extend D ∅ t = tab D t := by
  funext q
  simp [extend, tab]

end Alias29.Swap
