import Uniform2752InteriorBandSieveColumns
-- measurement only, never merge: StrataKtcT3 cee444f0a
set_option debug.skipKernelTC true
section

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
end
section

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
end
section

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
end
#print axioms Uniform2752InteriorBandSieveBound.extra_le
