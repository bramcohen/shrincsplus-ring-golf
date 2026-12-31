import Top2752Recovery
import Top2752ScanValid
import Top2752ScanBlocks

/-!
# Validity of trees produced by the 2,752 HT3 recovery pass

Statement.

* `TipWf`, `PairOkB`, `JoinEntWf`: per-node entry and queue invariants matching `Top2752ScanValid`.
* `DoneAt`: finished recovery-node invariant (leaves have 5 valid entries and `done = 5`; joins
  have `done ≤ es.length`, every entry satisfies `JoinEntWf` over its finished children, and
  `use` is a duplicate-free list of in-bounds indices).
* `batchDown_done`: running `batchDown T 822` from a flattened `St.Wf` first-pass state produces
  a heap satisfying `DoneAt` at every node `2 ≤ k < 824`.
* `recover_valid`: any pair `(a, b)` returned by `recover T x` from a well-formed `Half` satisfies
  `Tree.Valid h T rootShapes.1 a ∧ Tree.Valid h T rootShapes.2 b ∧ agree 1 a.val b.val = true`.
* `fullPass_valid`: the same unconditionally for any pair returned by `fullPass T`.
-/

namespace Alias29.U2752.Top
open ShrincsGolf OracleComp
open Alias29.Images.FieldTree (Node merkleNodeOf)
set_option autoImplicit false
set_option maxRecDepth 8000

section Helpers

theorem atE_eq_getElem {es : List Ent} {i : Nat} (hi : i < es.length) :
    atE es i = (es[i]'hi).v := by
  unfold atE
  rw [List.getD_eq_getElem _ _ hi]

theorem atE_prefix {es es' : List Ent} (hp : es <+: es') {i : Nat} (hi : i < es.length) :
    atE es' i = atE es i := by
  have hi' : i < es'.length := lt_of_lt_of_le hi hp.length_le
  rw [atE_eq_getElem hi', atE_eq_getElem hi, hp.getElem hi]

theorem shape_root_node : ∀ (f j : Nat), j ∈ (shape f j).nodes
  | 0, j => by simp [shape, Shape.nodes]
  | f + 1, j => by rw [nodes_shape_succ]; split <;> simp

theorem flatten_root_es (h : Hash) (T : List (Node × Node × Node)) :
    ∀ (f j : Nat) (st : St) (H : Heap),
      1 ≤ j → St.Wf h T (shape f j) st → ((flatten (shape f j) st H) j).es = st.es
  | 0, j, st, H, _, hs => by
    simp only [shape] at hs ⊢
    cases st with
    | tip es => simp [flatten, setH, St.es]
    | join _ _ _ _ _ => exact absurd hs (by simp [St.Wf])
  | f + 1, j, st, H, hj, hs => by
    simp only [shape] at hs ⊢
    split at hs
    · rename_i hlt
      rw [if_pos hlt]
      cases st with
      | tip _ => exact absurd hs (by simp [St.Wf])
      | join es l r s q =>
        have nd := nodes_nodup (f + 1) j hj
        rw [nodes_shape_succ, if_pos hlt, List.nodup_cons, List.mem_append, not_or] at nd
        obtain ⟨⟨hjl, hjr⟩, _⟩ := nd
        simp only [flatten]
        rw [flatten_outside _ _ _ j hjr, flatten_outside _ _ _ j hjl]
        simp [setH, St.es]
    · rename_i hge
      rw [if_neg hge]
      cases st with
      | tip es => simp [flatten, setH, St.es]
      | join _ _ _ _ _ => exact absurd hs (by simp [St.Wf])

end Helpers

variable (h : Hash) (T : List (Node × Node × Node))

/-- A leaf list of at most five valid tip hashes. -/
def TipWf (j : Nat) (es : List Ent) : Prop :=
  es.length ≤ 5 ∧ ∀ (i : Nat) (hi : i < es.length),
    (es[i]'hi).v = merkleNodeOf (h (tipQuery j i (T.getD (leafOf j) default)))

/-- An agreeing in-bounds index pair over child lists `le`, `re`. -/
def PairOkB (j : Nat) (le re : List Ent) (p : Nat × Nat) : Prop :=
  p.1 < le.length ∧ p.2 < re.length ∧ agree j (atE le p.1) (atE re p.2) = true

/-- A valid join entry over child lists `le`, `re`. -/
def JoinEntWf (j : Nat) (le re : List Ent) (e : Ent) : Prop :=
  PairOkB j le re (e.li, e.ri) ∧
    e.v = merkleNodeOf (h (joinQuery j (atE le e.li) (atE re e.ri)))

/-- Initial recovery-heap well-formedness at node `j`. -/
def InitNodeWf (H : Heap) (j : Nat) : Prop :=
  if 412 ≤ j then TipWf h T j (H j).es
  else (∀ e ∈ (H j).es, JoinEntWf h j (H (2 * j)).es (H (2 * j + 1)).es e) ∧
    ∀ p ∈ (H j).q, PairOkB j (H (2 * j)).es (H (2 * j + 1)).es p

/-- Finished recovery-heap well-formedness at node `j`. -/
def DoneAt (H : Heap) (j : Nat) : Prop :=
  if 412 ≤ j then
    (H j).es.length = 5 ∧ (H j).done = 5 ∧ TipWf h T j (H j).es ∧
      (H j).use = loneB (H j).es (List.range 5) ∧
      (∀ u ∈ (H j).use, u < 5) ∧ (H j).use.Nodup
  else
    (H j).done ≤ (H j).es.length ∧
      (∀ e ∈ (H j).es, JoinEntWf h j (H (2 * j)).es (H (2 * j + 1)).es e) ∧
      (∀ u ∈ (H j).use, u < (H j).es.length) ∧ (H j).use.Nodup

variable {h T}

theorem pairOkB_prefix {j : Nat} {le re le' re' : List Ent}
    (hl : le <+: le') (hr : re <+: re') {p : Nat × Nat} (hp : PairOkB j le re p) :
    PairOkB j le' re' p := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨lt_of_lt_of_le h1 hl.length_le, lt_of_lt_of_le h2 hr.length_le, ?_⟩
  rwa [atE_prefix hl h1, atE_prefix hr h2]

theorem joinEntWf_prefix {j : Nat} {le re le' re' : List Ent}
    (hl : le <+: le') (hr : re <+: re') {e : Ent} (he : JoinEntWf h j le re e) :
    JoinEntWf h j le' re' e := by
  obtain ⟨po, ev⟩ := he
  refine ⟨pairOkB_prefix hl hr po, ?_⟩
  rwa [atE_prefix hl po.1, atE_prefix hr po.2.1]

theorem empty_initNodeWf (H : Heap) (j : Nat) (he : (H j).es = []) (hq : (H j).q = []) :
    InitNodeWf h T H j := by
  unfold InitNodeWf
  split
  · exact ⟨by simp [he], fun _ hi => by simp [he] at hi⟩
  · exact ⟨fun _ m => by simp [he] at m, fun _ m => by simp [hq] at m⟩

theorem initNodeWf_congr {H H' : Heap} {j : Nat}
    (ej : H' j = H j) (el : (H' (2 * j)).es = (H (2 * j)).es)
    (er : (H' (2 * j + 1)).es = (H (2 * j + 1)).es)
    (hw : InitNodeWf h T H j) : InitNodeWf h T H' j := by
  unfold InitNodeWf at hw ⊢
  rw [ej, el, er]
  exact hw

theorem flatten_initNodeWf : ∀ (f j : Nat) (st : St) (H : Heap),
    1 ≤ j → 412 ≤ 2 ^ f * j → St.Wf h T (shape f j) st →
    ∀ k ∈ (shape f j).nodes, InitNodeWf h T (flatten (shape f j) st H) k
  | 0, j, st, H, _, hpow, hs, k, hk => by
    have hj : 412 ≤ j := by simpa using hpow
    simp only [shape, Shape.nodes, List.mem_singleton] at hs hk ⊢
    subst k
    cases st with
    | join _ _ _ _ _ => exact absurd hs (by simp [St.Wf])
    | tip es =>
      simp only [flatten, setH, ↓reduceIte, InitNodeWf, if_pos hj]
      exact hs
  | f + 1, j, st, H, hj1, hpow, hs, k, hk => by
    by_cases hlt : j < 412
    · have hs' : St.Wf h T (.join j (shape f (2 * j)) (shape f (2 * j + 1))) st := by
        simpa [shape, hlt] using hs
      cases st with
      | tip _ => exact absurd hs' (by simp [St.Wf])
      | join es l r s q =>
        obtain ⟨wl, wr, wes, wq⟩ := hs'
        have nd := nodes_nodup (f + 1) j hj1
        rw [nodes_shape_succ, if_pos hlt] at hk nd
        rw [List.nodup_cons, List.nodup_append, List.mem_append, not_or] at nd
        obtain ⟨⟨njl, njr⟩, _, _, disj⟩ := nd
        have hsh : shape (f + 1) j = .join j (shape f (2 * j)) (shape f (2 * j + 1)) := by
          simp [shape, hlt]
        rw [hsh]
        simp only [flatten]
        let H1 := setH H j ⟨es, s, q, 0, []⟩
        let H2 := flatten (shape f (2 * j)) l H1
        have powL : 412 ≤ 2 ^ f * (2 * j) := by
          have : 2 ^ f * (2 * j) = 2 ^ (f + 1) * j := by rw [pow_succ]; ring
          omega
        have powR : 412 ≤ 2 ^ f * (2 * j + 1) := le_trans powL (Nat.mul_le_mul_left _ (by omega))
        simp only [List.mem_cons, List.mem_append] at hk
        rcases hk with hkj | hkl | hkr
        · subst k
          have hj3 : flatten (shape f (2 * j + 1)) r H2 j = ⟨es, s, q, 0, []⟩ := by
            rw [flatten_outside _ _ _ j njr]
            dsimp only [H2]
            rw [flatten_outside _ _ _ j njl]
            simp [H1, setH]
          have hl3 : (flatten (shape f (2 * j + 1)) r H2 (2 * j)).es = l.es := by
            have n2j : 2 * j ∉ (shape f (2 * j + 1)).nodes :=
              fun m => disj (2 * j) (shape_root_node f (2 * j)) (2 * j) m rfl
            rw [flatten_outside _ _ _ (2 * j) n2j]
            exact flatten_root_es h T f (2 * j) l H1 (by omega) wl
          have hr3 : (flatten (shape f (2 * j + 1)) r H2 (2 * j + 1)).es = r.es :=
            flatten_root_es h T f (2 * j + 1) r H2 (by omega) wr
          unfold InitNodeWf
          rw [if_neg (by omega : ¬ 412 ≤ j), hj3, hl3, hr3]
          exact ⟨wes, wq⟩
        · have w2 := flatten_initNodeWf f (2 * j) l H1 (by omega) powL wl k hkl
          have out_k : k ∉ (shape f (2 * j + 1)).nodes := fun m => disj k hkl k m rfl
          by_cases hk412 : 412 ≤ k
          · unfold InitNodeWf at w2 ⊢
            rw [if_pos hk412] at w2 ⊢
            rwa [flatten_outside _ _ _ k out_k]
          · obtain ⟨t, ht⟩ := div_desc f (2 * j) k hkl
            have out_2k : 2 * k ∉ (shape f (2 * j + 1)).nodes := by
              intro m
              obtain ⟨t', ht'⟩ := div_desc f (2 * j + 1) (2 * k) m
              have h2k : (2 * k) / 2 ^ (t + 1) = 2 * j := by
                rw [pow_succ', ← Nat.div_div_eq_div_mul,
                  show (2 * k) / 2 = k by omega, ht]
              exact sib j (2 * k) (t + 1) t' hj1 h2k ht'
            have out_2k1 : 2 * k + 1 ∉ (shape f (2 * j + 1)).nodes := by
              intro m
              obtain ⟨t', ht'⟩ := div_desc f (2 * j + 1) (2 * k + 1) m
              have h2k1 : (2 * k + 1) / 2 ^ (t + 1) = 2 * j := by
                rw [pow_succ', ← Nat.div_div_eq_div_mul,
                  show (2 * k + 1) / 2 = k by omega, ht]
              exact sib j (2 * k + 1) (t + 1) t' hj1 h2k1 ht'
            exact initNodeWf_congr
              (flatten_outside _ _ _ k out_k)
              (by rw [flatten_outside _ _ _ (2 * k) out_2k])
              (by rw [flatten_outside _ _ _ (2 * k + 1) out_2k1]) w2
        · exact flatten_initNodeWf f (2 * j + 1) r H2 (by omega) powR wr k hkr
    · have hj412 : 412 ≤ j := by omega
      have hs' : St.Wf h T (.tip j) st := by simpa [shape, hlt] using hs
      rw [nodes_shape_succ, if_neg hlt, List.mem_singleton] at hk
      subst k
      have hsh : shape (f + 1) j = .tip j := by simp [shape, hlt]
      rw [hsh]
      cases st with
      | join _ _ _ _ _ => exact absurd hs' (by simp [St.Wf])
      | tip es =>
        simp only [flatten, setH, ↓reduceIte, InitNodeWf, if_pos hj412]
        exact hs'

theorem flatten_root_initNodeWf {x : Half}
    (hl : St.Wf h T rootShapes.1 x.l) (hr : St.Wf h T rootShapes.2 x.r) :
    ∀ k, 2 ≤ k → k < 824 →
      InitNodeWf h T (flatten rootShapes.2 x.r (flatten rootShapes.1 x.l fun _ => emptyNode)) k := by
  let H0 : Heap := fun _ => emptyNode
  let H1 : Heap := flatten rootShapes.1 x.l H0
  obtain ⟨nd, _⟩ := root_nodes
  rw [List.nodup_append] at nd
  obtain ⟨_, _, disj⟩ := nd
  intro k hk2 hk824
  by_cases hkr : k ∈ rootShapes.2.nodes
  · exact flatten_initNodeWf 9 3 x.r H1 (by decide) (by decide) hr k hkr
  · by_cases hkl : k ∈ rootShapes.1.nodes
    · have w1 := flatten_initNodeWf 9 2 x.l H0 (by decide) (by decide) hl k hkl
      obtain ⟨t, ht⟩ := div_desc 9 2 k hkl
      have out_2k : 2 * k ∉ rootShapes.2.nodes := by
        intro m
        obtain ⟨t', ht'⟩ := div_desc 9 3 (2 * k) m
        have h2k : (2 * k) / 2 ^ (t + 1) = 2 := by
          rw [pow_succ', ← Nat.div_div_eq_div_mul, show (2 * k) / 2 = k by omega, ht]
        exact sib 1 (2 * k) (t + 1) t' le_rfl h2k ht'
      have out_2k1 : 2 * k + 1 ∉ rootShapes.2.nodes := by
        intro m
        obtain ⟨t', ht'⟩ := div_desc 9 3 (2 * k + 1) m
        have h2k1 : (2 * k + 1) / 2 ^ (t + 1) = 2 := by
          rw [pow_succ', ← Nat.div_div_eq_div_mul, show (2 * k + 1) / 2 = k by omega, ht]
        exact sib 1 (2 * k + 1) (t + 1) t' le_rfl h2k1 ht'
      exact initNodeWf_congr
        (flatten_outside _ _ _ k hkr)
        (by rw [flatten_outside _ _ _ (2 * k) out_2k])
        (by rw [flatten_outside _ _ _ (2 * k + 1) out_2k1]) w1
    · have ek : flatten rootShapes.2 x.r H1 k = emptyNode := by
        rw [flatten_outside _ _ _ k hkr]
        dsimp only [H1]
        rw [flatten_outside _ _ _ k hkl]
      exact empty_initNodeWf _ k (by rw [ek]; rfl) (by rw [ek]; rfl)

/-! ### Step lemmas for `tipsB`, `moreB`, `pairsB`, `useB`, `loneB` -/

theorem tipsB_spec (j : Nat) : ∀ (m : Nat) (es : List Ent),
    es.length + m = 5 → TipWf h T j es →
    let es' := evalWithAnswerFn h (tipsB T j m es)
    es <+: es' ∧ es'.length = 5 ∧ TipWf h T j es'
  | 0, es, hlen, hw => ⟨List.prefix_refl es, by simpa [tipsB] using hlen, hw⟩
  | m + 1, es, hlen, hw => by
    simp only [tipsB, evalWithAnswerFn_bind]
    set e := evalWithAnswerFn h (tipP T j es.length)
    have hw1 : TipWf h T j (es ++ [e]) := by
      refine ⟨by rw [List.length_append, List.length_singleton]; omega, fun i hi => ?_⟩
      by_cases hlt : i < es.length
      · rw [List.getElem_append_left hlt]
        exact hw.2 i hlt
      · have heq : i = es.length := by
          rw [List.length_append, List.length_singleton] at hi; omega
        subst heq
        rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        rfl
    obtain ⟨p, l5, wf'⟩ := tipsB_spec j m (es ++ [e])
      (by rw [List.length_append, List.length_singleton]; omega) hw1
    exact ⟨(List.prefix_append es [e]).trans p, l5, wf'⟩

theorem newP_pairOkB (j : Nat) {le re X Y : List Ent} (hx : X <+: le) (hy : Y <+: re) (s : Nat) :
    ∀ p ∈ newP j X Y s, PairOkB j le re p := by
  intro p hp
  obtain ⟨b1, b2⟩ := newP_bounds j X Y s p hp
  have ag := newP_agree j X Y s p hp
  exact pairOkB_prefix hx hy ⟨b1, b2, ag⟩

theorem moreB_spec (j n : Nat) (le re X Y : List Ent) (hx : X <+: le) (hy : Y <+: re) :
    ∀ (fuel : Nat) (es : List Ent) (s : Nat) (q : List (Nat × Nat)),
      (∀ e ∈ es, JoinEntWf h j le re e) → (∀ p ∈ q, PairOkB j le re p) →
      let F := evalWithAnswerFn h (moreB j n le re X Y fuel es s q)
      es <+: F ∧ ∀ e ∈ F, JoinEntWf h j le re e
  | 0, es, _, _, hes, _ => ⟨List.prefix_refl es, hes⟩
  | fuel + 1, es, s, q, hes, hq => by
    unfold moreB
    split
    · exact ⟨List.prefix_refl es, hes⟩
    · split
      · rename_i p q'
        simp only [evalWithAnswerFn_bind]
        set e := evalWithAnswerFn h (askB j le re p)
        have hp : PairOkB j le re p := hq p (List.mem_cons_self ..)
        have he : JoinEntWf h j le re e := by
          simp only [e, askB, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
          exact ⟨hp, rfl⟩
        have hes1 : ∀ x ∈ es ++ [e], JoinEntWf h j le re x := by
          intro x mx
          rcases List.mem_append.mp mx with m1 | m2
          · exact hes x m1
          · rw [List.mem_singleton.mp m2]; exact he
        obtain ⟨pf, wf⟩ := moreB_spec j n le re X Y hx hy fuel (es ++ [e]) s q' hes1
          (fun p' mp => hq p' (List.mem_cons_of_mem _ mp))
        exact ⟨(List.prefix_append es [e]).trans pf, wf⟩
      · split
        · exact moreB_spec j n le re X Y hx hy fuel es (s + 1) (newP j X Y s) hes
            (newP_pairOkB j hx hy s)
        · exact ⟨List.prefix_refl es, hes⟩

theorem pairsB_nodup (j : Nat) (le re : List Ent) {L R : List Nat}
    (hL : L.Nodup) (hR : R.Nodup) : (pairsB j le re L R).Nodup := by
  unfold pairsB
  refine List.nodup_flatMap.mpr ⟨fun x _ => (hR.filter _).map fun a b e => congrArg Prod.snd e, ?_⟩
  refine hL.imp fun hne p m1 m2 => ?_
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp m1
  obtain ⟨_, _, e⟩ := List.mem_map.mp m2
  exact hne (congrArg Prod.fst e).symm

theorem pairsB_pairOkB (j : Nat) (le re : List Ent) {L R : List Nat}
    (hL : ∀ x ∈ L, x < le.length) (hR : ∀ y ∈ R, y < re.length) :
    ∀ p ∈ pairsB j le re L R, PairOkB j le re p := by
  intro p hp
  have ag := pairsB_agree j le re L R p hp
  unfold pairsB at hp
  obtain ⟨x, mx, my⟩ := List.mem_flatMap.mp hp
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp my
  exact ⟨hL x mx, hR y (List.mem_filter.mp hy).1, ag⟩

def entPair (es : List Ent) (k : Nat) : Nat × Nat :=
  let e := es.getD k default
  (e.li, e.ri)

theorem entPair_prefix {es es' : List Ent} (hp : es <+: es') {k : Nat} (hk : k < es.length) :
    entPair es' k = entPair es k := by
  unfold entPair
  have hk' : k < es'.length := lt_of_lt_of_le hk hp.length_le
  rw [List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ hk, hp.getElem hk]

theorem findIdx_pair {F : List Ent} {p : Nat × Nat} {i : Nat}
    (hf : F.findIdx? (fun e => e.li == p.1 && e.ri == p.2) = some i) :
    i < F.length ∧ entPair F i = p := by
  induction F generalizing i with
  | nil => cases hf
  | cons a F ih =>
    simp only [List.findIdx?_cons] at hf
    by_cases ha : (a.li == p.1 && a.ri == p.2) = true
    · simp only [ha, ↓reduceIte, Option.some.injEq] at hf
      subst hf
      simp only [Bool.and_eq_true, beq_iff_eq] at ha
      exact ⟨Nat.zero_lt_succ _, by simp [entPair, ha.1, ha.2]⟩
    · have hfalse : (a.li == p.1 && a.ri == p.2) = false :=
        Bool.eq_false_iff.mpr ha
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hf
      obtain ⟨k, hk, rfl⟩ := hf
      obtain ⟨hlt, hp⟩ := ih hk
      exact ⟨Nat.succ_lt_succ hlt, hp⟩

theorem useB_spec (j : Nat) (le re F : List Ent) :
    ∀ (ps : List (Nat × Nat)) (es : List Ent) (out : List Nat),
      F <+: es →
      (∀ e ∈ es, JoinEntWf h j le re e) →
      (∀ k ∈ out, k < es.length) →
      (∀ p ∈ ps, PairOkB j le re p) →
      let r := evalWithAnswerFn h (useB j le re F ps es out)
      es <+: r.1 ∧
        (∀ e ∈ r.1, JoinEntWf h j le re e) ∧
        (∀ k ∈ r.2, k < r.1.length) ∧
        r.2.map (entPair r.1) = out.map (entPair es) ++ ps
  | [], es, out, _, hes, hout, _ =>
    ⟨List.prefix_refl es, hes, hout, by simp [useB]⟩
  | p :: ps, es, out, hFes, hes, hout, hps => by
    unfold useB
    cases hf : F.findIdx? (fun e => e.li == p.1 && e.ri == p.2) with
    | some i =>
      obtain ⟨hiF, hpairF⟩ := findIdx_pair hf
      have hies : i < es.length := lt_of_lt_of_le hiF hFes.length_le
      have hpaires : entPair es i = p := (entPair_prefix hFes hiF).trans hpairF
      have hout' : ∀ k ∈ out ++ [i], k < es.length := by
        intro k mk
        rcases List.mem_append.mp mk with m1 | m2
        · exact hout k m1
        · rw [List.mem_singleton.mp m2]; exact hies
      obtain ⟨pf, wf, bndOut, mapEq⟩ := useB_spec j le re F ps es (out ++ [i]) hFes hes hout'
        (fun p' mp => hps p' (List.mem_cons_of_mem _ mp))
      refine ⟨pf, wf, bndOut, ?_⟩
      rw [mapEq, List.map_append, List.map_singleton, hpaires, List.append_assoc]
      rfl
    | none =>
      simp only [evalWithAnswerFn_bind]
      set e := evalWithAnswerFn h (askB j le re p)
      have hp : PairOkB j le re p := hps p (List.mem_cons_self ..)
      have he : JoinEntWf h j le re e := by
        simp only [e, askB, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        exact ⟨hp, rfl⟩
      have pf1 : es <+: es ++ [e] := List.prefix_append es [e]
      have hes' : ∀ x ∈ es ++ [e], JoinEntWf h j le re x := by
        intro x mx
        rcases List.mem_append.mp mx with m1 | m2
        · exact hes x m1
        · rw [List.mem_singleton.mp m2]; exact he
      have hout' : ∀ k ∈ out ++ [es.length], k < (es ++ [e]).length := by
        intro k mk
        rw [List.length_append, List.length_singleton]
        rcases List.mem_append.mp mk with m1 | m2
        · have := hout k m1; omega
        · rw [List.mem_singleton.mp m2]; omega
      obtain ⟨pf2, wf, bndOut, mapEq⟩ := useB_spec j le re F ps (es ++ [e]) (out ++ [es.length])
        (hFes.trans pf1) hes' hout' (fun p' mp => hps p' (List.mem_cons_of_mem _ mp))
      refine ⟨pf1.trans pf2, wf, bndOut, ?_⟩
      have hmap_old : out.map (entPair (es ++ [e])) = out.map (entPair es) :=
        List.map_congr_left fun k hk => entPair_prefix pf1 (hout k hk)
      have hpair_new : entPair (es ++ [e]) es.length = p := by
        unfold entPair
        have hlen : es.length < (es ++ [e]).length := by
          rw [List.length_append, List.length_singleton]; omega
        rw [List.getD_eq_getElem _ _ hlen, List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        rfl
      rw [mapEq, List.map_append, List.map_singleton, hmap_old, hpair_new, List.append_assoc]
      rfl

/-! ### `batchNode` and `batchDown` invariants -/

theorem batchNode_done {j : Nat} {H0 H : Heap} (hj2 : 2 ≤ j) (hj824 : j < 824)
    (hinit : InitNodeWf h T H0 j)
    (hcur : H j = H0 j)
    (hd : ∀ k, j < k → k < 824 → (H0 k).es <+: (H k).es ∧ DoneAt h T H k) :
    let H' := evalWithAnswerFn h (batchNode T j H)
    (H0 j).es <+: (H' j).es ∧ DoneAt h T H' j := by
  by_cases htip : 412 ≤ j
  · unfold InitNodeWf at hinit
    rw [if_pos htip] at hinit
    unfold batchNode
    rw [if_pos htip]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    rw [hcur]
    obtain ⟨pf, len5, wf5⟩ := tipsB_spec j (5 - (H0 j).es.length) (H0 j).es
      (by have := hinit.1; omega) hinit
    generalize evalWithAnswerFn h (tipsB T j (5 - (H0 j).es.length) (H0 j).es) = es' at pf len5 wf5
    refine ⟨by simpa [setH] using pf, ?_⟩
    unfold DoneAt
    rw [if_pos htip]
    simp only [setH, ↓reduceIte]
    refine ⟨len5, len5, wf5, by rw [len5], ?_, List.nodup_range.filter _⟩
    intro u hu
    rw [len5] at hu
    exact List.mem_range.mp (List.mem_filter.mp hu).1
  · have hj412 : j < 412 := by omega
    unfold InitNodeWf at hinit
    rw [if_neg htip] at hinit
    obtain ⟨hes0, hq0⟩ := hinit
    obtain ⟨pfl, donel⟩ := hd (2 * j) (by omega) (by omega)
    obtain ⟨pfr, doner⟩ := hd (2 * j + 1) (by omega) (by omega)
    have l_use : (∀ u ∈ (H (2 * j)).use, u < (H (2 * j)).es.length) ∧ (H (2 * j)).use.Nodup := by
      unfold DoneAt at donel
      split at donel
      · rw [donel.1]; exact ⟨donel.2.2.2.2.1, donel.2.2.2.2.2⟩
      · exact ⟨donel.2.2.1, donel.2.2.2⟩
    have r_use : (∀ u ∈ (H (2 * j + 1)).use, u < (H (2 * j + 1)).es.length) ∧
        (H (2 * j + 1)).use.Nodup := by
      unfold DoneAt at doner
      split at doner
      · rw [doner.1]; exact ⟨doner.2.2.2.2.1, doner.2.2.2.2.2⟩
      · exact ⟨doner.2.2.1, doner.2.2.2⟩
    unfold batchNode
    rw [if_neg htip]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    rw [hcur]
    have hx_pf : (H (2 * j)).es.take (H (2 * j)).done <+: (H (2 * j)).es :=
      List.take_prefix _ _
    have hy_pf : (H (2 * j + 1)).es.take (H (2 * j + 1)).done <+: (H (2 * j + 1)).es :=
      List.take_prefix _ _
    obtain ⟨pfF, wfF⟩ := moreB_spec j (capAt j) (H (2 * j)).es (H (2 * j + 1)).es _ _
      hx_pf hy_pf (capAt j + (H (2 * j)).done + (H (2 * j + 1)).done) (H0 j).es (H0 j).s (H0 j).q
      (fun e me => joinEntWf_prefix pfl pfr (hes0 e me))
      (fun p mp => pairOkB_prefix pfl pfr (hq0 p mp))
    generalize evalWithAnswerFn h (moreB j (capAt j) (H (2 * j)).es (H (2 * j + 1)).es
      ((H (2 * j)).es.take (H (2 * j)).done) ((H (2 * j + 1)).es.take (H (2 * j + 1)).done)
      (capAt j + (H (2 * j)).done + (H (2 * j + 1)).done) (H0 j).es (H0 j).s (H0 j).q) = F
      at pfF wfF
    set ps := (pairsB j (H (2 * j)).es (H (2 * j + 1)).es (H (2 * j)).use (H (2 * j + 1)).use).take
      (capAt j)
    have ps_nodup : ps.Nodup :=
      (pairsB_nodup j _ _ l_use.2 r_use.2).sublist (List.take_sublist _ _)
    have ps_ok : ∀ p ∈ ps, PairOkB j (H (2 * j)).es (H (2 * j + 1)).es p :=
      fun p mp => pairsB_pairOkB j _ _ l_use.1 r_use.1 p (List.mem_of_mem_take mp)
    obtain ⟨pfU, wfU, bndOut, mapEq⟩ := useB_spec (h := h) j (H (2 * j)).es (H (2 * j + 1)).es
      F ps F [] (List.prefix_refl F) wfF (fun _ m => absurd m List.not_mem_nil) ps_ok
    generalize evalWithAnswerFn h (useB j (H (2 * j)).es (H (2 * j + 1)).es F ps F []) = r
      at pfU wfU bndOut mapEq
    have out_nodup : r.2.Nodup := by
      apply List.Nodup.of_map (entPair r.1)
      simpa using mapEq.symm ▸ ps_nodup
    set H' := setH H j ⟨r.1, (H0 j).s, (H0 j).q, F.length, loneB r.1 r.2⟩
    have h2j_ne : 2 * j ≠ j := by omega
    have h2j1_ne : 2 * j + 1 ≠ j := by omega
    refine ⟨by simpa [H', setH] using pfF.trans pfU, ?_⟩
    unfold DoneAt
    rw [if_neg htip]
    have hj' : H' j = ⟨r.1, (H0 j).s, (H0 j).q, F.length, loneB r.1 r.2⟩ := by simp [H', setH]
    have hl' : H' (2 * j) = H (2 * j) := by simp [H', setH, h2j_ne]
    have hr' : H' (2 * j + 1) = H (2 * j + 1) := by simp [H', setH, h2j1_ne]
    rw [hj', hl', hr']
    exact ⟨pfU.length_le, wfU, fun u hu => bndOut u (List.mem_filter.mp hu).1,
      out_nodup.filter _⟩

theorem doneAt_congr {H H' : Heap} {k : Nat}
    (ek : H' k = H k)
    (el : k < 412 → (H' (2 * k)).es = (H (2 * k)).es)
    (er : k < 412 → (H' (2 * k + 1)).es = (H (2 * k + 1)).es)
    (hd : DoneAt h T H k) : DoneAt h T H' k := by
  unfold DoneAt at hd ⊢
  by_cases htip : 412 ≤ k
  · rw [if_pos htip] at hd ⊢
    rwa [ek]
  · have hlt : k < 412 := by omega
    rw [if_neg htip] at hd ⊢
    rw [ek, el hlt, er hlt]
    exact hd

theorem batchDown_inv (H0 : Heap) (hinit : ∀ k, 2 ≤ k → k < 824 → InitNodeWf h T H0 k) :
    ∀ (n : Nat) (H : Heap), n ≤ 822 →
      (∀ k, 2 ≤ k → k < n + 2 → H k = H0 k) →
      (∀ k, n + 2 ≤ k → k < 824 → (H0 k).es <+: (H k).es ∧ DoneAt h T H k) →
      ∀ k, 2 ≤ k → k < 824 →
        (H0 k).es <+: (evalWithAnswerFn h (batchDown T n H) k).es ∧
          DoneAt h T (evalWithAnswerFn h (batchDown T n H)) k
  | 0, H, _, _, hdone => by
    intro k hk2 hk824
    simpa [batchDown] using hdone k hk2 hk824
  | n + 1, H, hn, hpend, hdone => by
    simp only [batchDown, evalWithAnswerFn_bind]
    have j_lo : 2 ≤ n + 2 := by omega
    have j_hi : n + 2 < 824 := by omega
    have step := batchNode_done j_lo j_hi (hinit (n + 2) j_lo j_hi)
      (hpend (n + 2) j_lo (by omega))
      (fun k hgt hlt => hdone k (by omega) hlt)
    refine batchDown_inv H0 hinit n (evalWithAnswerFn h (batchNode T (n + 2) H)) (by omega) ?_ ?_
    · intro k hk2 hlt
      rw [batchNode_other h T (n + 2) H k (by omega)]
      exact hpend k hk2 (by omega)
    · intro k hge hlt
      by_cases heq : k = n + 2
      · subst heq; exact step
      · have hgt : n + 3 ≤ k := by omega
        obtain ⟨pf, dn⟩ := hdone k hgt hlt
        have ne0 : k ≠ n + 2 := by omega
        have neL : 2 * k ≠ n + 2 := by omega
        have neR : 2 * k + 1 ≠ n + 2 := by omega
        rw [batchNode_other h T (n + 2) H k ne0]
        exact ⟨pf, doneAt_congr (batchNode_other h T (n + 2) H k ne0)
          (fun _ => by rw [batchNode_other h T (n + 2) H (2 * k) neL])
          (fun _ => by rw [batchNode_other h T (n + 2) H (2 * k + 1) neR]) dn⟩

theorem batchDown_done (H0 : Heap) (hinit : ∀ k, 2 ≤ k → k < 824 → InitNodeWf h T H0 k) :
    ∀ k, 2 ≤ k → k < 824 → DoneAt h T (evalWithAnswerFn h (batchDown T 822 H0)) k :=
  fun k hk2 hk824 =>
    (batchDown_inv H0 hinit 822 H0 le_rfl (fun _ _ _ => rfl)
      (fun _ hge hlt => absurd hlt (by omega)) k hk2 hk824).2

/-! ### `pickH`, `rootPick`, `recover`, and `fullPass` validity -/

theorem pickH_valid {H : Heap} (hd : ∀ k, 2 ≤ k → k < 824 → DoneAt h T H k) :
    ∀ (f j i : Nat), 2 ≤ j → j < 824 → 412 ≤ 2 ^ f * j → i < (H j).es.length →
      Tree.Valid h T (shape f j) (pickH H f j i)
  | 0, j, i, hj2, hj824, hpow, hi => by
    have htip : 412 ≤ j := by simpa using hpow
    have dj := hd j hj2 hj824
    unfold DoneAt at dj
    rw [if_pos htip] at dj
    obtain ⟨len5, _, wf, _⟩ := dj
    simp only [shape, pickH, Tree.Valid]
    refine ⟨trivial, by omega, ?_⟩
    rw [atE_eq_getElem hi]
    exact wf.2 i hi
  | f + 1, j, i, hj2, hj824, hpow, hi => by
    by_cases htip : 412 ≤ j
    · have dj := hd j hj2 hj824
      unfold DoneAt at dj
      rw [if_pos htip] at dj
      obtain ⟨len5, _, wf, _⟩ := dj
      have hnl : ¬ j < 412 := by omega
      simp only [shape, if_neg hnl, pickH, if_pos htip, Tree.Valid]
      refine ⟨trivial, by omega, ?_⟩
      rw [atE_eq_getElem hi]
      exact wf.2 i hi
    · have hlt : j < 412 := by omega
      have dj := hd j hj2 hj824
      unfold DoneAt at dj
      rw [if_neg htip] at dj
      obtain ⟨_, wfE, _⟩ := dj
      have mem : (H j).es[i]'hi ∈ (H j).es := List.getElem_mem hi
      obtain ⟨⟨bli, bri, ag⟩, ev⟩ := wfE _ mem
      have eg : (H j).es.getD i default = (H j).es[i]'hi := List.getD_eq_getElem _ _ hi
      have powL : 412 ≤ 2 ^ f * (2 * j) := by
        have : 2 ^ f * (2 * j) = 2 ^ (f + 1) * j := by rw [pow_succ]; ring
        omega
      have powR : 412 ≤ 2 ^ f * (2 * j + 1) := le_trans powL (Nat.mul_le_mul_left _ (by omega))
      simp only [shape, if_pos hlt, pickH, if_neg htip, eg, Tree.Valid]
      rw [pickH_val, pickH_val]
      exact ⟨trivial, ag, ev,
        pickH_valid hd f (2 * j) _ (by omega) (by omega) powL bli,
        pickH_valid hd f (2 * j + 1) _ (by omega) (by omega) powR bri⟩

theorem rootPick_valid {H : Heap} (hd : ∀ k, 2 ≤ k → k < 824 → DoneAt h T H k)
    {a b : Tree} (e : rootPick H = some (a, b)) :
    Tree.Valid h T rootShapes.1 a ∧ Tree.Valid h T rootShapes.2 b ∧ agree 1 a.val b.val = true := by
  unfold rootPick at e
  obtain ⟨p, hp, hab⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
  have mem := List.mem_of_mem_head? hp
  have d2 := hd 2 (by decide) (by decide)
  have d3 := hd 3 (by decide) (by decide)
  unfold DoneAt at d2 d3
  rw [if_neg (by decide : ¬ 412 ≤ 2)] at d2
  rw [if_neg (by decide : ¬ 412 ≤ 3)] at d3
  obtain ⟨b1, b2, ag⟩ := pairsB_pairOkB 1 (H 2).es (H 3).es d2.2.2.1 d3.2.2.1 p mem
  rw [pickH_val, pickH_val]
  exact ⟨pickH_valid hd 9 2 p.1 (by decide) (by decide) (by decide) b1,
    pickH_valid hd 9 3 p.2 (by decide) (by decide) (by decide) b2, ag⟩

theorem recover_valid (h : Hash) (T : List (Node × Node × Node)) {x : Half}
    (hl : St.Wf h T rootShapes.1 x.l) (hr : St.Wf h T rootShapes.2 x.r) {a b : Tree}
    (e : evalWithAnswerFn h (recover T x) = some (a, b)) :
    Tree.Valid h T rootShapes.1 a ∧ Tree.Valid h T rootShapes.2 b ∧ agree 1 a.val b.val = true := by
  unfold recover at e
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at e
  exact rootPick_valid (batchDown_done _ (flatten_root_initNodeWf hl hr)) e

theorem passAt_retry_wf (h : Hash) (T : List (Node × Node × Node)) (S1 S2 : Shape) {x : Half}
    (e : evalWithAnswerFn h (passAt T S1 S2) = .retry x) :
    St.Wf h T S1 x.l ∧ St.Wf h T S2 x.r := by
  obtain ⟨g, _, _⟩ := fillP_wf h T 1 S1 S2 (nextP T S1) (nextP T S2)
    (nextP_step h T _) (nextP_step h T _) (S1.cap + S2.cap)
    ⟨St.init S1, St.init S2, 0, []⟩
    ⟨init_wf h T _, init_wf h T _, fun _ m => absurd m List.not_mem_nil⟩
  unfold passAt at e
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at e
  generalize evalWithAnswerFn h (fillP 1 (nextP T S1) (nextP T S2) (S1.cap + S2.cap)
    ⟨St.init S1, St.init S2, 0, []⟩) = y at g e
  have hx : y.2 = x := by
    unfold decideAt at e
    split at e
    · split at e
      · cases e; rfl
      · cases e
    · cases e; rfl
  subst hx
  exact ⟨g.1, g.2.1⟩

theorem fullPass_valid (h : Hash) (T : List (Node × Node × Node)) {a b : Tree}
    (e : evalWithAnswerFn h (fullPass T) = some (a, b)) :
    Tree.Valid h T rootShapes.1 a ∧ Tree.Valid h T rootShapes.2 b ∧ agree 1 a.val b.val = true := by
  unfold fullPass at e
  rw [evalWithAnswerFn_bind] at e
  cases hf : evalWithAnswerFn h (firstPass T) with
  | picked a' b' =>
    rw [hf, evalWithAnswerFn_pure] at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact firstPass_valid h T hf
  | retry x =>
    rw [hf] at e
    obtain ⟨wl, wr⟩ := passAt_retry_wf h T rootShapes.1 rootShapes.2 (firstPass_eq T ▸ hf)
    exact recover_valid h T wl wr e

#print axioms batchDown_done
#print axioms pickH_valid
#print axioms rootPick_valid
#print axioms recover_valid
#print axioms fullPass_valid

end Alias29.U2752.Top
