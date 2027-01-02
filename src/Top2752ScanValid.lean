import Top2752Scan

/-!
# The first-pass top pair is a valid hash tree

Status: proves that a first-pass pair is a valid hash tree for the two root shapes; not shown: any tie to the image, or the recovery pass.

Statement.

* `Tree.Valid h T S t`: the selected tree `t` has the shape `S` and is consistent with the hash
  `h` and the terminal triples `T`: at a leaf `j` it is `low v j n` with nonce `n < 5` and
  `v = merkleNodeOf (h (tipQuery j n (T.getD (leafOf j) default)))`; at a join `j` it is
  `up v j l r` with `l`, `r` valid for the two subshapes, `agree j l.val r.val` (low 120 bits
  equal modulo the join's modulus) and `v = merkleNodeOf (h (joinQuery j l.val r.val))`.
* `firstPass_valid`: if the first pass under `h` picks `(a, b)`, then `a` is valid for
  `shape 9 2`, `b` for `shape 9 3`, and `agree 1 a.val b.val`.

The proof carries an invariant of the scan state (`St.Wf`): every entry of a node indexes
existing entries of its children, its inputs agree, and its value is the hash of its inputs
(at a leaf, of the triple with the entry's index as nonce, at most five entries). Reading only
appends to a list (`Grows`), so these facts survive later reads.

What is tied to the image: nothing beyond `Top2752Scan`; these are facts about its Lean
functions under every hash.
-/

namespace Alias29.U2752.Top
open ShrincsGolf OracleComp
open Alias29.Images.FieldTree (Node merkleNodeOf)
set_option autoImplicit false

variable (h : Hash) (T : List (Node × Node × Node))

def Tree.Valid : Shape → Tree → Prop
  | .tip j, .low v j' n =>
    j' = j ∧ n < 5 ∧ v = merkleNodeOf (h (tipQuery j n (T.getD (leafOf j) default)))
  | .join j sl sr, .up v j' l r =>
    j' = j ∧ agree j l.val r.val = true ∧ v = merkleNodeOf (h (joinQuery j l.val r.val)) ∧
      Tree.Valid sl l ∧ Tree.Valid sr r
  | _, _ => False

/-- A queued or made pair at join `j` over the children's lists. -/
def PairOk (j : Nat) (l r : St) (p : Nat × Nat) : Prop :=
  p.1 < l.es.length ∧ p.2 < r.es.length ∧ agree j (l.at' p.1) (r.at' p.2) = true

def St.Wf : Shape → St → Prop
  | .tip j, .tip es => es.length ≤ 5 ∧ ∀ (i : Nat) (hi : i < es.length),
      (es[i]'hi).v = merkleNodeOf (h (tipQuery j i (T.getD (leafOf j) default)))
  | .join j sl sr, .join es l r _ q => St.Wf sl l ∧ St.Wf sr r ∧
      (∀ e ∈ es, PairOk j l r (e.li, e.ri) ∧
        e.v = merkleNodeOf (h (joinQuery j (l.at' e.li) (r.at' e.ri)))) ∧
      ∀ p ∈ q, PairOk j l r p
  | _, _ => False

theorem init_wf : ∀ S : Shape, St.Wf h T S (St.init S)
  | .tip _ => ⟨Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | .join _ l r => ⟨init_wf l, init_wf r, fun _ e => absurd e List.not_mem_nil,
      fun _ e => absurd e List.not_mem_nil⟩

theorem at'_grow {st st' : St} {ext : List Ent} (e : st'.es = st.es ++ ext) {i : Nat}
    (hi : i < st.es.length) : st'.at' i = st.at' i := by
  unfold St.at'
  rw [e, List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
    List.getD_eq_getElem _ _ hi, List.getElem_append_left hi]

theorem pairOk_grow {j : Nat} {l r l' r' : St} {a b : List Ent}
    (el : l'.es = l.es ++ a) (er : r'.es = r.es ++ b) {p : Nat × Nat}
    (hp : PairOk j l r p) : PairOk j l' r' p := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨?_, ?_, ?_⟩
  · rw [el, List.length_append]; omega
  · rw [er, List.length_append]; omega
  · rw [at'_grow el h1, at'_grow er h2]; exact h3

/-- A step that keeps `Wf` and only appends. -/
def Step (S : Shape) (n : St → OracleComp HashSpec (Bool × St)) : Prop :=
  ∀ st, St.Wf h T S st → St.Wf h T S (evalWithAnswerFn h (n st)).2 ∧
    ∃ ext, (evalWithAnswerFn h (n st)).2.es = st.es ++ ext

/-- The read state of join `j`. -/
def HalfWf (j : Nat) (sl sr : Shape) (x : Half) : Prop :=
  St.Wf h T sl x.l ∧ St.Wf h T sr x.r ∧ ∀ p ∈ x.q, PairOk j x.l x.r p

theorem newP_bounds (j : Nat) (X Y : List Ent) (s : Nat) :
    ∀ p ∈ newP j X Y s, p.1 < X.length ∧ p.2 < Y.length := by
  intro p hp
  unfold newP at hp
  split at hp
  · split at hp
    · exact absurd hp List.not_mem_nil
    · rename_i x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have hr := List.mem_range.mp (List.mem_filter.mp hi).1
      have hl : s / 2 < X.length := (List.getElem?_eq_some_iff.mp hx).1
      exact ⟨hl, by omega⟩
  · split at hp
    · exact absurd hp List.not_mem_nil
    · rename_i y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have hr := List.mem_range.mp (List.mem_filter.mp hi).1
      have hl : s / 2 < Y.length := (List.getElem?_eq_some_iff.mp hy).1
      exact ⟨by omega, hl⟩

theorem newP_ok (j : Nat) (l r : St) (s : Nat) : ∀ p ∈ newP j l.es r.es s, PairOk j l r p := by
  intro p hp
  obtain ⟨b1, b2⟩ := newP_bounds j l.es r.es s p hp
  exact ⟨b1, b2, newP_agree j l.es r.es s p hp⟩

theorem fillP_wf (j : Nat) (sl sr : Shape) (nl nr : St → OracleComp HashSpec (Bool × St))
    (kl : Step h T sl nl) (kr : Step h T sr nr) :
    ∀ (f : Nat) (x : Half), HalfWf h T j sl sr x →
      HalfWf h T j sl sr (evalWithAnswerFn h (fillP j nl nr f x)).2 ∧
      (∃ a, (evalWithAnswerFn h (fillP j nl nr f x)).2.l.es = x.l.es ++ a) ∧
      (∃ b, (evalWithAnswerFn h (fillP j nl nr f x)).2.r.es = x.r.es ++ b)
  | 0, x, hx => ⟨hx, ⟨[], (List.append_nil _).symm⟩, ⟨[], (List.append_nil _).symm⟩⟩
  | f + 1, x, hx => by
    unfold fillP
    split
    · exact ⟨hx, ⟨[], (List.append_nil _).symm⟩, ⟨[], (List.append_nil _).symm⟩⟩
    · rename_i hq
      have qe : x.q = [] := by simpa using hq
      split
      · simp only [evalWithAnswerFn_bind]
        obtain ⟨w1, ⟨e1, he1⟩⟩ := kl x.l hx.1
        generalize evalWithAnswerFn h (nl x.l) = y at w1 he1
        split
        · obtain ⟨g, ⟨a, ha⟩, ⟨b, hb⟩⟩ := fillP_wf j sl sr nl nr kl kr f
            ⟨y.2, x.r, x.s + 1, newP j y.2.es x.r.es x.s⟩ ⟨w1, hx.2.1, newP_ok j _ _ _⟩
          exact ⟨g, ⟨e1 ++ a, by rw [ha]; show y.2.es ++ a = _; rw [he1, List.append_assoc]⟩,
            ⟨b, hb⟩⟩
        · exact ⟨⟨w1, hx.2.1, fun p hp => by simp [qe] at hp⟩, ⟨e1, he1⟩,
            ⟨[], (List.append_nil _).symm⟩⟩
      · simp only [evalWithAnswerFn_bind]
        obtain ⟨w1, ⟨e1, he1⟩⟩ := kr x.r hx.2.1
        generalize evalWithAnswerFn h (nr x.r) = y at w1 he1
        split
        · obtain ⟨g, ⟨a, ha⟩, ⟨b, hb⟩⟩ := fillP_wf j sl sr nl nr kl kr f
            ⟨x.l, y.2, x.s + 1, newP j x.l.es y.2.es x.s⟩ ⟨hx.1, w1, newP_ok j _ _ _⟩
          exact ⟨g, ⟨a, ha⟩,
            ⟨e1 ++ b, by rw [hb]; show y.2.es ++ b = _; rw [he1, List.append_assoc]⟩⟩
        · exact ⟨⟨hx.1, w1, fun p hp => by simp [qe] at hp⟩, ⟨[], (List.append_nil _).symm⟩,
            ⟨e1, he1⟩⟩

theorem nextP_step : ∀ S : Shape, Step h T S (nextP T S)
  | .tip j => by
    intro st hs
    cases st with
    | join es l r s q => exact absurd hs (by simp [St.Wf])
    | tip es =>
      unfold nextP
      split
      · rename_i hlen
        simp only [tipP, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        refine ⟨⟨?_, ?_⟩, ⟨_, rfl⟩⟩
        · show (es ++ [_]).length ≤ 5
          rw [List.length_append, List.length_singleton]; omega
        · intro i hi
          show ((es ++ [_])[i]'hi).v = _
          by_cases hie : i < es.length
          · rw [List.getElem_append_left hie]
            exact hs.2 i hie
          · have hi' : i = es.length := by
              simp only [List.length_append, List.length_singleton] at hi; omega
            subst hi'
            rw [List.getElem_append_right (Nat.le_refl _)]
            simp only [Nat.sub_self, List.getElem_cons_zero]
            rfl
      · exact ⟨hs, ⟨[], (List.append_nil _).symm⟩⟩
  | .join j tl tr => by
    have kl := nextP_step tl
    have kr := nextP_step tr
    intro st hs
    cases st with
    | tip es => exact absurd hs (by simp [St.Wf])
    | join es l r s q =>
      obtain ⟨wl, wr, wes, wq⟩ := hs
      unfold nextP
      split
      · simp only [evalWithAnswerFn_bind]
        obtain ⟨g, ⟨a, ha⟩, ⟨b, hb⟩⟩ := fillP_wf h T j tl tr (nextP T tl) (nextP T tr) kl kr
          (tl.cap + tr.cap) ⟨l, r, s, q⟩ ⟨wl, wr, wq⟩
        generalize evalWithAnswerFn h (fillP j (nextP T tl) (nextP T tr) (tl.cap + tr.cap)
          ⟨l, r, s, q⟩) = x at g ha hb
        have old : ∀ e ∈ es, PairOk j x.2.l x.2.r (e.li, e.ri) ∧
            e.v = merkleNodeOf (h (joinQuery j (x.2.l.at' e.li) (x.2.r.at' e.ri))) := by
          intro e he
          obtain ⟨po, ev⟩ := wes e he
          refine ⟨pairOk_grow ha hb po, ?_⟩
          rw [at'_grow ha po.1, at'_grow hb po.2.1]
          exact ev
        obtain ⟨bb, y⟩ := x
        cases bb with
        | false => exact ⟨⟨g.1, g.2.1, old, g.2.2⟩, ⟨[], (List.append_nil _).symm⟩⟩
        | true =>
          cases hq : y.q with
          | nil =>
            simp only at g ⊢
            exact ⟨⟨g.1, g.2.1, old, fun _ e => absurd e List.not_mem_nil⟩,
              ⟨[], (List.append_nil _).symm⟩⟩
          | cons p q' =>
            simp only [askP, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
            refine ⟨⟨g.1, g.2.1, ?_, ?_⟩, ⟨_, rfl⟩⟩
            · intro e he
              rcases List.mem_append.mp he with e1 | e1
              · exact old e e1
              · rw [List.mem_singleton.mp e1]
                exact ⟨g.2.2 p (by rw [hq]; exact List.mem_cons_self ..), rfl⟩
            · intro p' hp'
              exact g.2.2 p' (by rw [hq]; exact List.mem_cons_of_mem _ hp')
      · exact ⟨⟨wl, wr, wes, wq⟩, ⟨[], (List.append_nil _).symm⟩⟩

theorem pick_valid : ∀ (S : Shape) (st : St), St.Wf h T S st →
    ∀ i < st.es.length, Tree.Valid h T S (pick S st i)
  | .tip j, .tip es, hs, i, hi => by
    have hi' : i < es.length := hi
    refine ⟨rfl, lt_of_lt_of_le hi' hs.1, ?_⟩
    show (es.getD i default).v = _
    rw [List.getD_eq_getElem _ _ hi']
    exact hs.2 i hi'
  | .tip j, .join _ _ _ _ _, hs, _, _ => absurd hs (by simp [St.Wf])
  | .join j sl sr, .tip _, hs, _, _ => absurd hs (by simp [St.Wf])
  | .join j sl sr, .join es l r s q, hs, i, hi => by
    obtain ⟨wl, wr, wes, _⟩ := hs
    have mem : es[i]'hi ∈ es := List.getElem_mem hi
    obtain ⟨⟨b1, b2, ag⟩, ev⟩ := wes _ mem
    have g : es.getD i default = es[i]'hi := List.getD_eq_getElem _ _ hi
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · rw [pick_val, pick_val, g]; exact ag
    · show (es.getD i default).v = _
      rw [pick_val, pick_val, g]; exact ev
    · rw [g]; exact pick_valid sl l wl _ b1
    · rw [g]; exact pick_valid sr r wr _ b2

/-- The root decision with the two subshapes as parameters. -/
def decideAt (S1 S2 : Shape) (x : Half) : Outcome :=
  match x.q with
  | p :: _ =>
    if x.l.twins || x.r.twins then .retry x
    else .picked (pick S1 x.l p.1) (pick S2 x.r p.2)
  | [] => .retry x

/-- The first pass with the two subshapes as parameters. -/
def passAt (S1 S2 : Shape) : OracleComp HashSpec Outcome := do
  let x ← fillP 1 (nextP T S1) (nextP T S2) (S1.cap + S2.cap) ⟨St.init S1, St.init S2, 0, []⟩
  pure (decideAt S1 S2 x.2)

theorem firstPass_eq : firstPass T = passAt T rootShapes.1 rootShapes.2 := rfl

theorem passAt_valid (S1 S2 : Shape) {a b : Tree}
    (e : evalWithAnswerFn h (passAt T S1 S2) = .picked a b) :
    Tree.Valid h T S1 a ∧ Tree.Valid h T S2 b ∧ agree 1 a.val b.val = true := by
  obtain ⟨g, _, _⟩ := fillP_wf h T 1 S1 S2 (nextP T S1) (nextP T S2) (nextP_step h T _)
    (nextP_step h T _) (S1.cap + S2.cap) ⟨St.init S1, St.init S2, 0, []⟩
    ⟨init_wf h T _, init_wf h T _, fun _ e => absurd e List.not_mem_nil⟩
  unfold passAt at e
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at e
  generalize evalWithAnswerFn h (fillP 1 (nextP T S1) (nextP T S2) (S1.cap + S2.cap)
    ⟨St.init S1, St.init S2, 0, []⟩) = x at g e
  unfold decideAt at e
  split at e
  · rename_i p q hq
    split at e
    · cases e
    · cases e
      obtain ⟨b1, b2, ag⟩ := g.2.2 p (by rw [hq]; exact List.mem_cons_self ..)
      refine ⟨pick_valid h T _ _ g.1 _ b1, pick_valid h T _ _ g.2.1 _ b2, ?_⟩
      rw [pick_val, pick_val]; exact ag
  · cases e

theorem firstPass_valid {a b : Tree} (e : evalWithAnswerFn h (firstPass T) = .picked a b) :
    Tree.Valid h T rootShapes.1 a ∧ Tree.Valid h T rootShapes.2 b ∧ agree 1 a.val b.val = true :=
  passAt_valid h T rootShapes.1 rootShapes.2 (firstPass_eq T ▸ e)

end Alias29.U2752.Top
