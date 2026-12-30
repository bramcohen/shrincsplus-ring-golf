import Uniform2752InteriorBandSieveExtraGroup
import Uniform2752InteriorBandSieveChains

/-!
General lemmas for the completion tables.

* `interleave`: a list of short sets is an interleaving of per-column lists of
  `(set, profile)` pairs, each pair carrying the set's profile. One linear pass,
  in the kernel, computes each profile once.
* `keys_congr`: the grouped sum of `group_sum` only sees the members of the
  entry list.
* `wcheck`: a row list sorted by group index sums `fee · mult` per group to a
  literal weight list; then any sum of `fee · mult · M (group)` over the rows
  is the weighted sum over the list.
-/

namespace Uniform2752InteriorBandSieveComplete
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveBinsRef Uniform2752InteriorBandSieveShortRef
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveGroup Uniform2752InteriorBandSieveExtraGroup

/-! ## Interleavings -/

section
variable {π : Type} [BEq π] [LawfulBEq π]

/-- `ps` is the interleaving of the lists `Ls`, the element `p` going to list
`cf p` with its value `pf p`. -/
def interleave (cf : List Nat → Nat) (pf : List Nat → π) :
    List (List Nat) → List (List (List Nat × π)) → Bool
  | [], Ls => Ls.all (·.isEmpty)
  | p :: ps, Ls =>
    match Ls.getD (cf p) [] with
    | x :: rest => x.1 == p && x.2 == pf p && interleave cf pf ps (Ls.set (cf p) rest)
    | [] => false

theorem getD_set_ne {δ : Type} (L : List (List δ)) (c c' : Nat) (v : List δ) (h : c ≠ c') :
    (L.set c v).getD c' [] = L.getD c' [] := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem getD_set_eq {δ : Type} (L : List (List δ)) (c : Nat) (v : List δ) (h : c < L.length) :
    (L.set c v).getD c [] = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h]
  rfl

theorem lt_of_getD_ne {δ : Type} (L : List (List δ)) (c : Nat) (x : δ) (rest : List δ)
    (h : L.getD c [] = x :: rest) : c < L.length := by
  apply Nat.lt_of_not_le
  intro hc
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hc] at h
  cases h

/-- What an interleaving gives: every pair is a set of `ps` in its list with its
value, and every set of `ps` is in its list. -/
theorem interleave_sound (cf : List Nat → Nat) (pf : List Nat → π) :
    ∀ (ps : List (List Nat)) (Ls : List (List (List Nat × π))), interleave cf pf ps Ls = true →
      (∀ c, ∀ x ∈ Ls.getD c [], x.1 ∈ ps ∧ cf x.1 = c ∧ x.2 = pf x.1) ∧
      (∀ p ∈ ps, (p, pf p) ∈ Ls.getD (cf p) [])
  | [], Ls, h => by
    simp only [interleave, List.all_eq_true, List.isEmpty_iff] at h
    refine ⟨fun c x hx => ?_, fun p hp => absurd hp List.not_mem_nil⟩
    have : Ls.getD c [] = [] := by
      rw [List.getD_eq_getElem?_getD]
      cases hc : Ls[c]? with
      | none => rfl
      | some l => exact h l (List.mem_of_getElem? hc)
    rw [this] at hx
    exact absurd hx List.not_mem_nil
  | p :: ps, Ls, h => by
    unfold interleave at h
    split at h
    · rename_i x rest hL
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have hlt := lt_of_getD_ne Ls (cf p) x rest hL
      obtain ⟨A, B⟩ := interleave_sound cf pf ps _ h3
      refine ⟨fun c y hy => ?_, fun p' hp' => ?_⟩
      · by_cases hc : cf p = c
        · subst hc
          rw [hL] at hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨h1 ▸ List.mem_cons_self .., by rw [h1], by rw [h1]; exact h2⟩
          · have := A (cf p) y (by rw [getD_set_eq _ _ _ hlt]; exact hy)
            exact ⟨List.mem_cons_of_mem _ this.1, this.2.1, this.2.2⟩
        · have := A c y (by rw [getD_set_ne _ _ _ _ hc]; exact hy)
          exact ⟨List.mem_cons_of_mem _ this.1, this.2.1, this.2.2⟩
      · rcases List.mem_cons.mp hp' with rfl | hp'
        · subst h1
          rw [hL]
          exact List.mem_cons.mpr (Or.inl (by rw [← h2]))
        · have := B p' hp'
          by_cases hc : cf p = cf p'
          · rw [← hc] at this ⊢
            rw [getD_set_eq _ _ _ hlt] at this
            rw [hL]
            exact List.mem_cons_of_mem _ this
          · rwa [getD_set_ne _ _ _ _ hc] at this
    · exact absurd h (by simp)

end

/-! ## Entry lists with the same members -/

section
variable {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]

theorem keys_mem (E E' : List (α × β)) (h : ∀ e, e ∈ E ↔ e ∈ E') (k : α) : k ∈ keysOf E ↔ k ∈ keysOf E' := by
  simp only [keysOf, mem_dedup, List.mem_map]
  exact ⟨fun ⟨e, he, hk⟩ => ⟨e, (h e).mp he, hk⟩, fun ⟨e, he, hk⟩ => ⟨e, (h e).mpr he, hk⟩⟩

theorem items_mem (E E' : List (α × β)) (h : ∀ e, e ∈ E ↔ e ∈ E') (k : α) (x : β) :
    x ∈ itemsOf E k ↔ x ∈ itemsOf E' k := by
  simp only [itemsOf, mem_dedup, List.mem_map, List.mem_filter]
  exact ⟨fun ⟨e, ⟨he, hk⟩, hx⟩ => ⟨e, ⟨(h e).mp he, hk⟩, hx⟩, fun ⟨e, ⟨he, hk⟩, hx⟩ => ⟨e, ⟨(h e).mpr he, hk⟩, hx⟩⟩

theorem keys_congr (E E' : List (α × β)) (h : ∀ e, e ∈ E ↔ e ∈ E') (G : α → List β → Nat)
    (hG : ∀ k P P', (∀ x, x ∈ P ↔ x ∈ P') → G k P = G k P') :
    ((keysOf E).map fun k => G k (itemsOf E k)).sum = ((keysOf E').map fun k => G k (itemsOf E' k)).sum := by
  rw [sum_nodup_eq _ (keysOf E) (keysOf E') (nodup_keysOf E) (nodup_keysOf E') (keys_mem E E' h)]
  exact congrArg List.sum (List.map_congr_left fun k _ => hG k _ _ (items_mem E E' h k))

end

/-! ## Weights per group -/

/-- Rows `(code, key, group)` sorted by group; `W` lists `(group, Σ fee · mult)`. -/
def wcheck : List (Nat × BinKey × Nat) → List (Nat × Nat) → Bool
  | T, [] => T.isEmpty
  | T, (g, w) :: W =>
    let blk := T.takeWhile fun r => r.2.2 == g
    (!blk.isEmpty) && (blk.map fun r => r.2.1.2.2.2.2 * r.2.1.2.2.1).sum == w &&
      wcheck (T.dropWhile fun r => r.2.2 == g) W

theorem sum_takeWhile {δ : Type} (p : δ → Bool) (f : δ → Nat) (l : List δ) :
    (l.map f).sum = ((l.takeWhile p).map f).sum + ((l.dropWhile p).map f).sum := by
  have := congrArg (fun l => (l.map f).sum) (List.takeWhile_append_dropWhile (p := p) (l := l))
  simp only [List.map_append, List.sum_append] at this
  exact this.symm

theorem mem_takeWhile_eq {δ : Type} (p : δ → Bool) (x : δ) (l : List δ) (h : x ∈ l.takeWhile p) : p x = true :=
  mem_takeWhile_imp p x l h

theorem wcheck_sum (M : Nat → Nat) : ∀ (W : List (Nat × Nat)) (T : List (Nat × BinKey × Nat)),
    wcheck T W = true →
    (T.map fun r => r.2.1.2.2.2.2 * r.2.1.2.2.1 * M r.2.2).sum = (W.map fun gw => gw.2 * M gw.1).sum
  | [], T, h => by
    simp only [wcheck, List.isEmpty_iff] at h
    subst h
    rfl
  | (g, w) :: W, T, h => by
    simp only [wcheck, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    obtain ⟨⟨_, hw⟩, hrest⟩ := h
    rw [sum_takeWhile (fun r : Nat × BinKey × Nat => r.2.2 == g), wcheck_sum M W _ hrest, List.map_cons,
      List.sum_cons]
    congr 1
    have : ∀ r ∈ T.takeWhile (fun r : Nat × BinKey × Nat => r.2.2 == g), r.2.2 = g := fun r hr => by
      simpa using mem_takeWhile_eq _ r T hr
    rw [List.map_congr_left fun r hr => by rw [this r hr], ← hw]
    generalize T.takeWhile (fun r : Nat × BinKey × Nat => r.2.2 == g) = B
    induction B with
    | nil => simp
    | cons b B ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_mul, ih]

end Uniform2752InteriorBandSieveComplete
