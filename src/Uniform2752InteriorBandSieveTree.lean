import Uniform2752InteriorBandSieveColumns

/-!
Grouping without sorting.

The kernel cannot sort lists of tens of thousands of entries. Instead it runs
each entry once down a search tree of keys (`KT`), marking the entry's item
as seen in the key's leaf. If every entry finds its key with the item among
the key's items, and at the end every item of every leaf has been seen, the
leaves are exactly the keys of the entries with their items (`tree_sum`).

A second pass (`AT`) adds `fee · mult` into the leaf of each row's group, and
the result must be a literal tree of group weights (`acc_sum`).
-/

namespace Uniform2752InteriorBandSieveTree
set_option linter.unusedSectionVars false
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveBinsRef Uniform2752InteriorBandSieveShortRef
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveGroup Uniform2752InteriorBandSieveExtraGroup
open Uniform2752InteriorBandSieveComplete Uniform2752InteriorBandSieveColumns

section
variable {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]

/-! ## Grouping from four facts -/

theorem group_sum_of (E : List (α × β)) (T : List (α × List β))
    (f1 : ∀ e ∈ E, ∃ r ∈ T, r.1 = e.1 ∧ e.2 ∈ r.2)
    (f2 : ∀ r ∈ T, ∀ x ∈ r.2, (r.1, x) ∈ E)
    (f3 : (T.map (·.1)).Nodup)
    (f4 : ∀ r ∈ T, ∃ e ∈ E, e.1 = r.1)
    (G : α → List β → Nat) (hG : ∀ k P P', (∀ x, x ∈ P ↔ x ∈ P') → G k P = G k P') :
    ((keysOf E).map fun k => G k (itemsOf E k)).sum = (T.map fun r => G r.1 r.2).sum := by
  have items : ∀ r ∈ T, ∀ x, x ∈ r.2 ↔ x ∈ itemsOf E r.1 := by
    intro r hr x
    rw [itemsOf, mem_dedup, List.mem_map]
    constructor
    · intro hx
      exact ⟨(r.1, x), List.mem_filter.mpr ⟨f2 r hr x hx, by simp⟩, rfl⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨he, hk⟩ := List.mem_filter.mp he
      have hk : e.1 = r.1 := by simpa using hk
      obtain ⟨r', hr', hk', hx⟩ := f1 e he
      have : r' = r := eq_of_nodup_map (·.1) _ f3 r' hr' r hr (hk'.trans hk)
      rw [← this]
      exact hx
  have keys : ∀ k, k ∈ keysOf E ↔ k ∈ T.map (·.1) := by
    intro k
    rw [keysOf, mem_dedup, List.mem_map, List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨r, hr, hk, _⟩ := f1 e he
      exact ⟨r, hr, hk⟩
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨e, he, hk⟩ := f4 r hr
      exact ⟨e, he, hk⟩
  calc ((keysOf E).map fun k => G k (itemsOf E k)).sum
      = ((T.map (·.1)).map fun k => G k (itemsOf E k)).sum := sum_nodup_eq _ _ _ (nodup_dedup _) f3 keys
    _ = (T.map fun r => G r.1 r.2).sum := by
        rw [List.map_map]
        refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
        exact hG _ _ _ fun x => (items r hr x).symm

/-! ## The key tree -/

/-- Buckets of leaves `(key, group, unseen items)`, below nodes split by code. -/
inductive KT (α β : Type) where
  | bucket (L : List (α × Nat × List β))
  | node (piv : Nat) (l r : KT α β)

variable (enc : α → Nat) (gP : Nat → List β)

def stepL (e : α × β) : List (α × Nat × List β) → Option (List (α × Nat × List β))
  | [] => none
  | x :: L =>
    if x.1 == e.1 then (if (gP x.2.1).contains e.2 then some ((x.1, x.2.1, x.2.2.erase e.2) :: L) else none)
    else (stepL e L).map (x :: ·)

def step (e : α × β) : KT α β → Option (KT α β)
  | .bucket L => (stepL gP e L).map .bucket
  | .node piv l r =>
    if enc e.1 < piv then (step e l).map (fun l' => .node piv l' r) else (step e r).map (fun r' => .node piv l r')

def run : KT α β → List (α × β) → Option (KT α β)
  | t, [] => some t
  | t, e :: E =>
    match step enc gP e t with
    | some t' => run t' E
    | none => none

def leaves : KT α β → List (α × Nat × List β)
  | .bucket L => L
  | .node _ l r => leaves l ++ leaves r

/-- Every item unseen. -/
def prime : KT α β → KT α β
  | .bucket L => .bucket (L.map fun x => (x.1, x.2.1, gP x.2.1))
  | .node piv l r => .node piv (prime l) (prime r)

def strip (x : α × Nat × List β) : α × Nat := (x.1, x.2.1)

def GoodL (S : α × β → Prop) (L : List (α × Nat × List β)) : Prop :=
  ∀ x ∈ L, ∀ y ∈ gP x.2.1, y ∈ x.2.2 ∨ S (x.1, y)

theorem goodL_append (S : α × β → Prop) (L M : List (α × Nat × List β)) :
    GoodL gP S (L ++ M) ↔ GoodL gP S L ∧ GoodL gP S M := by
  unfold GoodL
  simp only [List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem goodL_mono (S S' : α × β → Prop) (hS : ∀ p, S p → S' p) (L : List (α × Nat × List β))
    (h : GoodL gP S L) : GoodL gP S' L := fun x hx y hy => (h x hx y hy).imp_right (hS _)

theorem stepL_spec (e : α × β) : ∀ (L L' : List (α × Nat × List β)), stepL gP e L = some L' →
    L'.map strip = L.map strip ∧ (∃ x ∈ L, x.1 = e.1 ∧ e.2 ∈ gP x.2.1) ∧
    (∀ S, GoodL gP S L → GoodL gP (fun p => S p ∨ p = e) L')
  | [], _, h => by simp [stepL] at h
  | x :: L, L', h => by
    unfold stepL at h
    by_cases hk : (x.1 == e.1) = true
    · rw [if_pos hk] at h
      by_cases hc : (gP x.2.1).contains e.2 = true
      · rw [if_pos hc] at h
        cases h
        have hk' : x.1 = e.1 := by simpa using hk
        have hc' : e.2 ∈ gP x.2.1 := by simpa using hc
        refine ⟨by simp [strip], ⟨x, List.mem_cons_self .., hk', hc'⟩, fun S hS => ?_⟩
        intro z hz y hy
        rcases List.mem_cons.mp hz with rfl | hz
        · rcases hS x (List.mem_cons_self ..) y hy with hu | hs
          · by_cases hye : y = e.2
            · right; right
              rw [hye, hk']
            · left
              exact (List.mem_erase_of_ne hye).mpr hu
          · right; left; exact hs
        · exact (hS z (List.mem_cons_of_mem _ hz) y hy).imp_right Or.inl
      · rw [if_neg hc] at h
        cases h
    · rw [if_neg hk] at h
      cases hL : stepL gP e L with
      | none => rw [hL] at h; cases h
      | some L'' =>
        rw [hL] at h
        cases h
        obtain ⟨a, ⟨z, hz, hz1, hz2⟩, c⟩ := stepL_spec e L L'' hL
        refine ⟨by simp [a], ⟨z, List.mem_cons_of_mem _ hz, hz1, hz2⟩, fun S hS => ?_⟩
        intro w hw y hy
        rcases List.mem_cons.mp hw with rfl | hw
        · exact (hS w (List.mem_cons_self ..) y hy).imp_right Or.inl
        · exact c S (fun z hz => hS z (List.mem_cons_of_mem _ hz)) w hw y hy

theorem step_spec (e : α × β) : ∀ (t t' : KT α β), step enc gP e t = some t' →
    (leaves t').map strip = (leaves t).map strip ∧ (∃ x ∈ leaves t, x.1 = e.1 ∧ e.2 ∈ gP x.2.1) ∧
    (∀ S, GoodL gP S (leaves t) → GoodL gP (fun p => S p ∨ p = e) (leaves t'))
  | .bucket L, t', h => by
    unfold step at h
    cases hL : stepL gP e L with
    | none => rw [hL] at h; cases h
    | some L' =>
      rw [hL] at h
      cases h
      exact stepL_spec gP e L L' hL
  | .node piv l r, t', h => by
    unfold step at h
    by_cases hp : enc e.1 < piv
    · rw [if_pos hp] at h
      cases hl : step enc gP e l with
      | none => rw [hl] at h; cases h
      | some l' =>
        rw [hl] at h
        cases h
        obtain ⟨a, ⟨z, hz, hz1, hz2⟩, c⟩ := step_spec e l l' hl
        refine ⟨by simp only [leaves, List.map_append, a], ⟨z, by simp [leaves, hz], hz1, hz2⟩, fun S hS => ?_⟩
        simp only [leaves] at hS ⊢
        rw [goodL_append] at hS ⊢
        exact ⟨c S hS.1, goodL_mono gP _ _ (fun _ h => Or.inl h) _ hS.2⟩
    · rw [if_neg hp] at h
      cases hr : step enc gP e r with
      | none => rw [hr] at h; cases h
      | some r' =>
        rw [hr] at h
        cases h
        obtain ⟨a, ⟨z, hz, hz1, hz2⟩, c⟩ := step_spec e r r' hr
        refine ⟨by simp only [leaves, List.map_append, a], ⟨z, by simp [leaves, hz], hz1, hz2⟩, fun S hS => ?_⟩
        simp only [leaves] at hS ⊢
        rw [goodL_append] at hS ⊢
        exact ⟨goodL_mono gP _ _ (fun _ h => Or.inl h) _ hS.1, c S hS.2⟩

theorem run_spec : ∀ (E : List (α × β)) (t t' : KT α β), run enc gP t E = some t' →
    (leaves t').map strip = (leaves t).map strip ∧ (∀ e ∈ E, ∃ x ∈ leaves t, x.1 = e.1 ∧ e.2 ∈ gP x.2.1) ∧
    (∀ S, GoodL gP S (leaves t) → GoodL gP (fun p => S p ∨ p ∈ E) (leaves t'))
  | [], t, t', h => by
    simp only [run, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun e he => absurd he List.not_mem_nil,
      fun S hS => goodL_mono gP _ _ (fun _ h => Or.inl h) _ hS⟩
  | e :: E, t, t', h => by
    unfold run at h
    cases hs : step enc gP e t with
    | none => rw [hs] at h; cases h
    | some t1 =>
      rw [hs] at h
      obtain ⟨a1, b1, c1⟩ := step_spec enc gP e t t1 hs
      obtain ⟨a2, b2, c2⟩ := run_spec E t1 t' h
      refine ⟨a2.trans a1, fun e' he' => ?_, fun S hS => ?_⟩
      · rcases List.mem_cons.mp he' with rfl | he'
        · exact b1
        · obtain ⟨x, hx, hx1, hx2⟩ := b2 e' he'
          have : strip x ∈ (leaves t).map strip := a1 ▸ List.mem_map.mpr ⟨x, hx, rfl⟩
          obtain ⟨z, hz, hzx⟩ := List.mem_map.mp this
          have h1 : z.1 = x.1 := by have := congrArg Prod.fst hzx; exact this
          have h2 : z.2.1 = x.2.1 := by have := congrArg Prod.snd hzx; exact this
          exact ⟨z, hz, h1.trans hx1, h2 ▸ hx2⟩
      · have := c2 _ (c1 S hS)
        refine goodL_mono gP _ _ ?_ _ this
        rintro p ((hp | rfl) | hp)
        · exact Or.inl hp
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ hp)

theorem leaves_prime : ∀ t : KT α β, leaves (prime gP t) = (leaves t).map fun x => (x.1, x.2.1, gP x.2.1)
  | .bucket L => rfl
  | .node _ l r => by simp only [prime, leaves, List.map_append, leaves_prime l, leaves_prime r]

theorem nodup_of_incr (f : α → Nat) : ∀ l : List α, incr (l.map f) = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.map_cons] at h
    refine List.nodup_cons.mpr ⟨fun ha => ?_, nodup_of_incr f l (incr_tail _ _ h)⟩
    have := incr_head _ _ h (f a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
    exact Nat.lt_irrefl _ this

/-- The tree check gives the grouped sum over the leaves of the literal tree. -/
theorem tree_sum (E : List (α × β)) (t t' : KT α β)
    (hrun : run enc gP (prime gP t) E = some t')
    (hdone : (leaves t').all (fun x => x.2.2.isEmpty) = true)
    (hne : (leaves t).all (fun x => !(gP x.2.1).isEmpty) = true)
    (hinc : incr ((leaves t).map fun x => enc x.1) = true)
    (G : α → List β → Nat) (hG : ∀ k P P', (∀ x, x ∈ P ↔ x ∈ P') → G k P = G k P') :
    ((keysOf E).map fun k => G k (itemsOf E k)).sum = ((leaves t).map fun x => G x.1 (gP x.2.1)).sum := by
  obtain ⟨a, b, c⟩ := run_spec enc gP E _ _ hrun
  rw [leaves_prime] at a b
  have g0 : GoodL gP (fun _ => False) (leaves (prime gP t)) := by
    rw [leaves_prime]
    intro x hx y hy
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
    exact Or.inl hy
  have g1 := c _ g0
  -- the leaves of t', stripped, are those of t
  have st : ∀ x ∈ leaves t, ∃ x' ∈ leaves t', strip x' = strip x := by
    intro x hx
    have : strip x ∈ (leaves t').map strip := by
      rw [a, List.map_map]
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    obtain ⟨x', hx', h⟩ := List.mem_map.mp this
    exact ⟨x', hx', h⟩
  have seen : ∀ x ∈ leaves t, ∀ y ∈ gP x.2.1, (x.1, y) ∈ E := by
    intro x hx y hy
    obtain ⟨x', hx', hs⟩ := st x hx
    have h1 : x'.1 = x.1 := by have := congrArg Prod.fst hs; exact this
    have h2 : x'.2.1 = x.2.1 := by have := congrArg Prod.snd hs; exact this
    have hu : x'.2.2 = [] := by
      have := List.all_eq_true.mp hdone x' hx'
      simpa using this
    rcases g1 x' hx' y (h2 ▸ hy) with hm | hm
    · rw [hu] at hm
      exact absurd hm List.not_mem_nil
    · rcases hm with hm | hm
      · exact absurd hm id
      · rw [← h1]; exact hm
  let T := (leaves t).map fun x => (x.1, gP x.2.1)
  have hT : ((leaves t).map fun x => G x.1 (gP x.2.1)) = T.map fun r => G r.1 r.2 := by
    simp only [T, List.map_map]
    rfl
  rw [hT]
  refine group_sum_of E T ?_ ?_ ?_ ?_ G hG
  · intro e he
    obtain ⟨x, hx, h1, h2⟩ := b e he
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    exact ⟨(z.1, gP z.2.1), List.mem_map.mpr ⟨z, hz, rfl⟩, h1, h2⟩
  · intro r hr y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact seen x hx y hy
  · have e : T.map (·.1) = (leaves t).map (·.1) := by simp only [T, List.map_map]; rfl
    rw [e]
    exact nodup_of_incr enc _ (by rw [List.map_map]; exact hinc)
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    have hne' := List.all_eq_true.mp hne x hx
    cases hp : gP x.2.1 with
    | nil => rw [hp] at hne'; simp at hne'
    | cons y _ =>
      exact ⟨(x.1, y), seen x hx y (by rw [hp]; exact List.mem_cons_self ..), rfl⟩

end

/-! ## The weight tree -/

inductive AT where
  | leaf (g w : Nat)
  | node (piv : Nat) (l r : AT)
  deriving DecidableEq

def AT.add (g v : Nat) : AT → Option AT
  | .leaf g' w => if g == g' then some (.leaf g' (w + v)) else none
  | .node piv l r => if g < piv then (l.add g v).map (fun l' => .node piv l' r) else (r.add g v).map (fun r' => .node piv l r')

def AT.run : AT → List (Nat × Nat) → Option AT
  | t, [] => some t
  | t, x :: xs =>
    match t.add x.1 x.2 with
    | some t' => t'.run xs
    | none => none

def AT.zero : AT → AT
  | .leaf g _ => .leaf g 0
  | .node piv l r => .node piv l.zero r.zero

def AT.wl : AT → List (Nat × Nat)
  | .leaf g w => [(g, w)]
  | .node _ l r => l.wl ++ r.wl

theorem AT.add_sum (M : Nat → Nat) (g v : Nat) : ∀ t t' : AT, t.add g v = some t' →
    (t'.wl.map fun x => x.2 * M x.1).sum = (t.wl.map fun x => x.2 * M x.1).sum + v * M g
  | .leaf g' w, t', h => by
    unfold AT.add at h
    by_cases hg : (g == g') = true
    · rw [if_pos hg] at h
      cases h
      have : g = g' := by simpa using hg
      subst this
      simp [AT.wl, Nat.add_mul]
    · rw [if_neg hg] at h; cases h
  | .node piv l r, t', h => by
    unfold AT.add at h
    by_cases hp : g < piv
    · rw [if_pos hp] at h
      cases hl : l.add g v with
      | none => rw [hl] at h; cases h
      | some l' =>
        rw [hl] at h; cases h
        simp only [AT.wl, List.map_append, List.sum_append, AT.add_sum M g v l l' hl]
        omega
    · rw [if_neg hp] at h
      cases hr : r.add g v with
      | none => rw [hr] at h; cases h
      | some r' =>
        rw [hr] at h; cases h
        simp only [AT.wl, List.map_append, List.sum_append, AT.add_sum M g v r r' hr]
        omega

theorem AT.run_sum (M : Nat → Nat) : ∀ (xs : List (Nat × Nat)) (t t' : AT), t.run xs = some t' →
    (t'.wl.map fun x => x.2 * M x.1).sum = (t.wl.map fun x => x.2 * M x.1).sum + (xs.map fun x => x.2 * M x.1).sum
  | [], t, t', h => by
    simp only [AT.run, Option.some.injEq] at h
    subst h
    simp
  | x :: xs, t, t', h => by
    unfold AT.run at h
    cases ha : t.add x.1 x.2 with
    | none => rw [ha] at h; cases h
    | some t1 =>
      rw [ha] at h
      rw [AT.run_sum M xs t1 t' h, AT.add_sum M x.1 x.2 t t1 ha, List.map_cons, List.sum_cons]
      omega

theorem AT.zero_sum (M : Nat → Nat) : ∀ t : AT, (t.zero.wl.map fun x => x.2 * M x.1).sum = 0
  | .leaf _ _ => by simp [AT.zero, AT.wl]
  | .node _ l r => by simp only [AT.zero, AT.wl, List.map_append, List.sum_append, AT.zero_sum M l, AT.zero_sum M r]

theorem acc_sum (M : Nat → Nat) (xs : List (Nat × Nat)) (W : AT) (h : W.zero.run xs = some W) :
    (xs.map fun x => x.2 * M x.1).sum = (W.wl.map fun x => x.2 * M x.1).sum := by
  rw [AT.run_sum M xs W.zero W h, AT.zero_sum, Nat.zero_add]

/-! ## A column -/

/-- The rows of a key tree for column `c`: leaves `(rest, ages, mult, fee)`
with group and unseen items. -/
abbrev CKey := List Nat × List Nat × Nat × Nat

def bk (c : Nat) (x : CKey) : BinKey := (x.1, x.2.1, x.2.2.1, c, x.2.2.2)

/-- The key tree of column `c` on the column's own keys. -/
def ktOf (c : Nat) : KT CKey Profile → KT BinKey Profile
  | .bucket L => .bucket (L.map fun x => (bk c x.1, x.2.1, x.2.2))
  | .node piv l r => .node piv (ktOf c l) (ktOf c r)

theorem leaves_ktOf (c : Nat) : ∀ t : KT CKey Profile,
    leaves (ktOf c t) = (leaves t).map fun x => (bk c x.1, x.2.1, x.2.2)
  | .bucket L => rfl
  | .node _ l r => by simp only [ktOf, leaves, List.map_append, leaves_ktOf c l, leaves_ktOf c r]

theorem extra_tree (col : Nat) (gP : Nat → List Profile) (gL : Nat → Nat)
    (t : KT CKey Profile) (t' : KT BinKey Profile) (W : AT)
    (hrun : run encK gP (prime gP (ktOf col t)) (entriesL col) = some t')
    (hdone : (leaves t').all (fun x => x.2.2.isEmpty) = true)
    (hne : (leaves t).all (fun x => !(gP x.2.1).isEmpty) = true)
    (hinc : incr ((leaves t).map fun x => encK (bk col x.1)) = true)
    (hl : (leaves t).all (fun x => x.1.2.1.length == gL x.2.1) = true)
    (hW : W.zero.run ((leaves t).map fun x => (x.2.1, x.1.2.2.2 * x.1.2.2.1)) = some W)
    (q r : Nat) (caps : List Nat) (i h : Nat) :
    extraRef q r caps i h col = (W.wl.map fun x => x.2 * Mg q r caps i h (gL x.1) (gP x.1)).sum := by
  rw [extra_split, keys_congr _ _ (entries_cols col) _ fun k P P' => G_congr q r caps i h k P P']
  rw [tree_sum encK gP (entriesL col) (ktOf col t) t' hrun hdone
    (by rw [leaves_ktOf, List.all_map]; exact hne)
    (by rw [leaves_ktOf, List.map_map]; exact hinc) _ (G_congr q r caps i h)]
  rw [← acc_sum (fun g => Mg q r caps i h (gL g) (gP g)) _ W hW, leaves_ktOf, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  have hlen : x.1.2.1.length = gL x.2.1 := by
    have := List.all_eq_true.mp hl x hx
    simpa using this
  simp only [Function.comp, G_Mg, bk, hlen]


/-- A run that ends with every item seen. -/
def doneRun {α β : Type} : Option (KT α β) → Bool
  | some t' => (leaves t').all (fun x => x.2.2.isEmpty)
  | none => false

theorem extra_tree' (col : Nat) (gP : Nat → List Profile) (gL : Nat → Nat) (t : KT CKey Profile) (W : AT)
    (hrun : doneRun (run encK gP (prime gP (ktOf col t)) (entriesL col)) = true)
    (hne : (leaves t).all (fun x => !(gP x.2.1).isEmpty) = true)
    (hinc : incr ((leaves t).map fun x => encK (bk col x.1)) = true)
    (hl : (leaves t).all (fun x => x.1.2.1.length == gL x.2.1) = true)
    (hW : W.zero.run ((leaves t).map fun x => (x.2.1, x.1.2.2.2 * x.1.2.2.1)) = some W)
    (q r : Nat) (caps : List Nat) (i h : Nat) :
    extraRef q r caps i h col = (W.wl.map fun x => x.2 * Mg q r caps i h (gL x.1) (gP x.1)).sum := by
  cases hr : run encK gP (prime gP (ktOf col t)) (entriesL col) with
  | none => rw [hr] at hrun; exact absurd hrun (by simp [doneRun])
  | some t' =>
    rw [hr] at hrun
    exact extra_tree col gP gL t t' W hr hrun hne hinc hl hW q r caps i h


/-! ## Literal helpers with fixed types (cheap to elaborate) -/

abbrev KLeaf := CKey × Nat × List Profile

def kl (r a : List Nat) (m f g : Nat) : KLeaf := ((r, a, m, f), g, [])

def kb (L : List KLeaf) : KT CKey Profile := .bucket L

def kn (piv : Nat) (l r : KT CKey Profile) : KT CKey Profile := .node piv l r

def al (g w : Nat) : AT := .leaf g w

def an (piv : Nat) (l r : AT) : AT := .node piv l r

end Uniform2752InteriorBandSieveTree
