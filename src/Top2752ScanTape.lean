import Top2752ScanCalls

/-!
# The first pass of the 2,752 HT3 scan on a tape

Status: proves that on a fed, rich tape every step of the first pass adds one entry and its
pairs are the tape's; not shown: the tape from the sample space (`Fed`, `Rich` are inputs), the
call count (`Top2752ScanTapeCalls`), the recovery pass.

Statement. Fix answers `τ c k` for node `c`, entry `k`; entry `k` of node `c` is worth
`E τ c k = merkleNodeOf (τ c k)`, `full τ c` lists the `capAt c` entries of node `c`, and
`found τ j s` lists, in the order of `newP`, the agreeing pairs found by the first `s`
alternating reads of the two full child lists of join `j`. `Q τ T c k` is the query that makes
entry `k` of node `c` on the tape: `tipQuery c k` with the leaf's triple at a leaf, and at a
join the `joinQuery` of the `k`-th pair of `found` over all reads.

Inputs, each named:
* `Fed τ h T`: for every node `1 ≤ c < 824` and `k < capAt c`, `h (Q τ T c k) = τ c k`.
* `Rich τ`: every join `1 ≤ j < 412` has at least `capAt j` pairs over all reads.

Results:
* `newP_full`: on the machine's prefix lists a read finds the pairs it finds on the full lists.
* `fillP_spec` / `nextP_grows`: every child step adds one entry; the machine's pairs (entries
  then queue) are `found τ j s`, `s` the reads so far, and a node with `t` entries stopped at
  the first read whose pairs reach `t` (`Inv`).
-/

namespace Alias29.U2752.Top.Tape
open ShrincsGolf OracleComp
open Alias29.Images.FieldTree (Node merkleNodeOf)
open Alias29.U2752.Top
set_option autoImplicit false

variable (τ : Nat → Nat → BitVec 256)

def E (c k : Nat) : Node := merkleNodeOf (τ c k)

/-- The full list of node `c`: `capAt c` entries, entry `k` worth `E τ c k`. -/
def full (c : Nat) : List Ent := (List.range (capAt c)).map fun k => ⟨E τ c k, 0, 0⟩

/-- Pairs found at join `j` by the first `s` reads of the full child lists. -/
def found (j s : Nat) : List (Nat × Nat) :=
  ((List.range s).map fun t => newP j (full τ (2 * j)) (full τ (2 * j + 1)) t).flatten

/-- Values agree with the tape on a list. -/
def Vals (c : Nat) (X : List Ent) : Prop := ∀ k < X.length, (X.getD k default).v = E τ c k

variable {τ}

theorem found_zero (j : Nat) : found τ j 0 = [] := rfl

theorem found_succ (j s : Nat) :
    found τ j (s + 1) = found τ j s ++ newP j (full τ (2 * j)) (full τ (2 * j + 1)) s := by
  simp [found, List.range_succ]

theorem full_length (c : Nat) : (full τ c).length = capAt c := by simp [full]

theorem full_get {c k : Nat} (hk : k < capAt c) : (full τ c).getD k default = ⟨E τ c k, 0, 0⟩ := by
  rw [List.getD_eq_getElem _ _ (by rw [full_length]; exact hk)]
  simp [full]

theorem full_get? {c k : Nat} (hk : k < capAt c) : (full τ c)[k]? = some ⟨E τ c k, 0, 0⟩ := by
  rw [List.getElem?_eq_getElem (by rw [full_length]; exact hk)]
  simp [full]

theorem vals_get? {c : Nat} {X : List Ent} (h : Vals τ c X) {k : Nat} (hk : k < X.length) :
    ∃ x, X[k]? = some x ∧ x.v = E τ c k := by
  refine ⟨X[k], List.getElem?_eq_getElem hk, ?_⟩
  have := h k hk
  rwa [List.getD_eq_getElem _ _ hk] at this

/-- On the machine's prefix lists a read finds the same pairs as on the full lists. -/
theorem newP_full (j s : Nat) (X Y : List Ent) (hX : Vals τ (2 * j) X) (hY : Vals τ (2 * j + 1) Y)
    (lx : X.length = (s + 2) / 2) (ly : Y.length = (s + 1) / 2)
    (hl : s / 2 < capAt (2 * j)) (hr : s / 2 < capAt (2 * j + 1)) :
    newP j X Y s = newP j (full τ (2 * j)) (full τ (2 * j + 1)) s := by
  unfold newP
  split_ifs with ev
  · obtain ⟨x, hx, xv⟩ := vals_get? hX (show s / 2 < X.length by omega)
    rw [hx, full_get? hl]
    simp only
    have m1 : min (s / 2) Y.length = s / 2 := by omega
    have m2 : min (s / 2) (full τ (2 * j + 1)).length = s / 2 := by rw [full_length]; omega
    rw [m1, m2, xv]
    congr 1
    apply List.filter_congr
    intro i hi
    rw [List.mem_range] at hi
    rw [hY i (by omega), full_get (by omega)]
  · obtain ⟨y, hy, yv⟩ := vals_get? hY (show s / 2 < Y.length by omega)
    rw [hy, full_get? hr]
    simp only
    have m1 : min (s / 2 + 1) X.length = s / 2 + 1 := by omega
    have m2 : min (s / 2 + 1) (full τ (2 * j)).length = s / 2 + 1 := by rw [full_length]; omega
    rw [m1, m2, yv]
    congr 1
    apply List.filter_congr
    intro i hi
    rw [List.mem_range] at hi
    rw [hX i (by omega), full_get (by omega)]

/-! ### Found pairs -/

theorem found_prefix (j : Nat) {s s' : Nat} (h : s ≤ s') : found τ j s <+: found τ j s' := by
  induction s' with
  | zero => rw [Nat.le_zero.mp h]
  | succ n ih =>
    rcases Nat.lt_or_ge s (n + 1) with lt | ge
    · rw [found_succ]
      exact (ih (by omega)).trans (List.prefix_append _ _)
    · rw [show s = n + 1 by omega]

theorem newP_bounds (j t : Nat) (X Y : List Ent) :
    ∀ p ∈ newP j X Y t, p.1 < (t + 2) / 2 ∧ p.2 < (t + 1) / 2 := by
  intro p hp
  unfold newP at hp
  split_ifs at hp with ev
  · split at hp
    · exact absurd hp List.not_mem_nil
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have := List.mem_range.mp (List.mem_filter.mp hi).1
      constructor <;> simp only <;> omega
  · split at hp
    · exact absurd hp List.not_mem_nil
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have := List.mem_range.mp (List.mem_filter.mp hi).1
      constructor <;> simp only <;> omega

theorem found_bounds (j s : Nat) : ∀ p ∈ found τ j s, p.1 < (s + 1) / 2 ∧ p.2 < s / 2 := by
  induction s with
  | zero => intro p hp; exact absurd hp List.not_mem_nil
  | succ n ih =>
    intro p hp
    rw [found_succ] at hp
    rcases List.mem_append.mp hp with hp | hp
    · have := ih p hp; omega
    · have := newP_bounds j n _ _ p hp; omega

/-! ### Shapes, queries and the invariant -/

def idx : Shape → Nat
  | .tip j => j
  | .join j _ _ => j

/-- Joins in `1..411` with children `2j`, `2j + 1`; tips in `412..823`. -/
def WF : Shape → Prop
  | .tip j => 412 ≤ j ∧ j < 824
  | .join j l r => 1 ≤ j ∧ j < 412 ∧ idx l = 2 * j ∧ idx r = 2 * j + 1 ∧ WF l ∧ WF r

theorem capAt_tip {j : Nat} (h : 412 ≤ j) : capAt j = 5 := by
  unfold capAt Uniform2752.Top.cap; rw [if_neg (by omega)]

theorem cap_wf : ∀ {S : Shape}, WF S → S.cap = capAt (idx S)
  | .tip _, h => (capAt_tip h.1).symm
  | .join _ _ _, _ => rfl

theorem child_caps {j : Nat} (h1 : 1 ≤ j) (h2 : j < 412) : capAt (2 * j + 1) = capAt (2 * j) := by
  have := (Uniform2752.Top.schedule ⟨j - 1, by omega⟩).2.2
  simp only [show j - 1 + 1 = j by omega] at this
  unfold capAt
  rw [this.1, this.2]

variable (τ) in
/-- The query that makes entry `k` of node `c`, on the tape. -/
def Q (T : List (Node × Node × Node)) (c k : Nat) : Query :=
  if 412 ≤ c then tipQuery c k (T.getD (leafOf c) default)
  else
    let p := (found τ c (capAt (2 * c) + capAt (2 * c + 1))).getD k (0, 0)
    joinQuery c (E τ (2 * c) p.1) (E τ (2 * c + 1) p.2)

variable (τ) in
def Inv : Shape → St → Prop
  | .tip c, .tip es => es.length ≤ 5 ∧ Vals τ c es
  | .join j tl tr, .join es l r s q =>
    Inv tl l ∧ Inv tr r ∧ l.es.length = (s + 1) / 2 ∧ r.es.length = s / 2 ∧
      s ≤ capAt (2 * j) + capAt (2 * j + 1) ∧
      es.map (fun e => (e.li, e.ri)) ++ q = found τ j s ∧ Vals τ j es ∧ es.length ≤ capAt j ∧
      (s = 0 ∨ (found τ j (s - 1)).length < es.length)
  | _, _ => False

theorem inv_vals : ∀ {S : Shape} {st : St}, Inv τ S st → Vals τ (idx S) st.es
  | .tip _, .tip _, h => h.2
  | .join _ _ _, .join _ _ _ _ _, h => h.2.2.2.2.2.2.1
  | .tip _, .join _ _ _ _ _, h => h.elim
  | .join _ _ _, .tip _, h => h.elim

theorem init_es : ∀ S : Shape, (St.init S).es = []
  | .tip _ => rfl
  | .join _ _ _ => rfl

theorem inv_init : ∀ S : Shape, Inv τ S (St.init S)
  | .tip _ => ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | .join _ l r => ⟨inv_init l, inv_init r, by rw [init_es]; rfl, by rw [init_es]; rfl, Nat.zero_le _, rfl,
      fun _ h => absurd h (Nat.not_lt_zero _), Nat.zero_le _, Or.inl rfl⟩

variable (τ) in
/-- A half-state of join `j` that has delivered the pairs `d`. -/
def HInv (j : Nat) (tl tr : Shape) (d : List (Nat × Nat)) (x : Half) : Prop :=
  Inv τ tl x.l ∧ Inv τ tr x.r ∧ x.l.es.length = (x.s + 1) / 2 ∧ x.r.es.length = x.s / 2 ∧
    x.s ≤ capAt (2 * j) + capAt (2 * j + 1) ∧ d ++ x.q = found τ j x.s

variable (h : Hash)

variable (τ) in
/-- A child step that always delivers one more entry below the cap. -/
def Grows (S : Shape) (n : St → OracleComp HashSpec (Bool × St)) : Prop :=
  ∀ st, Inv τ S st → st.es.length < S.cap →
    (evalWithAnswerFn h (n st)).1 = true ∧ Inv τ S (evalWithAnswerFn h (n st)).2 ∧
      (evalWithAnswerFn h (n st)).2.es.length = st.es.length + 1

theorem fillP_spec (j : Nat) (h1 : 1 ≤ j) (h2 : j < 412) (tl tr : Shape) (wl : WF tl) (wr : WF tr)
    (il : idx tl = 2 * j) (ir : idx tr = 2 * j + 1)
    (nl nr : St → OracleComp HashSpec (Bool × St)) (gl : Grows τ h tl nl) (gr : Grows τ h tr nr)
    (d : List (Nat × Nat))
    (rich : d.length < (found τ j (capAt (2 * j) + capAt (2 * j + 1))).length) :
    ∀ (f : Nat) (x : Half), HInv τ j tl tr d x → capAt (2 * j) + capAt (2 * j + 1) ≤ x.s + f →
      (evalWithAnswerFn h (fillP j nl nr f x)).1 = true ∧
      HInv τ j tl tr d (evalWithAnswerFn h (fillP j nl nr f x)).2 ∧
      (evalWithAnswerFn h (fillP j nl nr f x)).2.q ≠ [] ∧
      (x.q ≠ [] → (evalWithAnswerFn h (fillP j nl nr f x)).2 = x) ∧
      (x.q = [] → x.s < (evalWithAnswerFn h (fillP j nl nr f x)).2.s ∧
        (found τ j ((evalWithAnswerFn h (fillP j nl nr f x)).2.s - 1)).length ≤ d.length) := by
  have cc := child_caps h1 h2
  have capl : tl.cap = capAt (2 * j) := by rw [cap_wf wl, il]
  have capr : tr.cap = capAt (2 * j + 1) := by rw [cap_wf wr, ir]
  -- an empty queue before the last read means fewer than all pairs
  have short (x : Half) (hx : HInv τ j tl tr d x) (hq : x.q = []) :
      x.s < capAt (2 * j) + capAt (2 * j + 1) := by
    obtain ⟨_, _, _, _, hs, e⟩ := hx
    rw [hq, List.append_nil] at e
    rcases Nat.lt_or_ge x.s (capAt (2 * j) + capAt (2 * j + 1)) with lt | ge
    · exact lt
    · rw [show x.s = capAt (2 * j) + capAt (2 * j + 1) by omega] at e
      rw [e] at rich; omega
  intro f
  induction f with
  | zero =>
    intro x hx hf
    by_cases hq : x.q = []
    · have := short x hx hq; omega
    · have e : evalWithAnswerFn h (fillP j nl nr 0 x) = (!x.q.isEmpty, x) := rfl
      rw [e]
      exact ⟨by simpa using hq, hx, hq, fun _ => rfl, fun e => absurd e hq⟩
  | succ f ih =>
    intro x hx hf
    by_cases hq : x.q = []
    · have lt := short x hx hq
      obtain ⟨il', ir', ll, lr, hs, e⟩ := hx
      rw [hq, List.append_nil] at e
      unfold fillP
      rw [if_neg (by simp [hq])]
      split_ifs with ev
      · -- read the left child
        rw [evalWithAnswerFn_bind]
        obtain ⟨g1, g2, g3⟩ := gl x.l il' (by rw [capl]; omega)
        rw [if_pos g1]
        let y : Half := ⟨(evalWithAnswerFn h (nl x.l)).2, x.r, x.s + 1,
          newP j (evalWithAnswerFn h (nl x.l)).2.es x.r.es x.s⟩
        have hy : HInv τ j tl tr d y := by
          refine ⟨g2, ir', by simp only [y]; omega, by simp only [y]; omega,
            by simp only [y]; omega, ?_⟩
          show d ++ newP j _ _ x.s = found τ j (x.s + 1)
          rw [found_succ, ← e]
          congr 1
          refine newP_full j x.s _ _ (il ▸ inv_vals g2) (ir ▸ inv_vals ir') ?_ ?_ ?_ ?_
          · rw [g3]; omega
          · omega
          · omega
          · omega
        obtain ⟨r1, r2, r3, r4, r5⟩ := ih y hy (by simp only [y]; omega)
        refine ⟨r1, r2, r3, fun h' => absurd hq h', fun _ => ?_⟩
        by_cases qy : y.q = []
        · obtain ⟨a, b⟩ := r5 qy
          exact ⟨by simp only [y] at a; omega, b⟩
        · rw [r4 qy]
          refine ⟨by simp only [y]; omega, ?_⟩
          simp only [y, Nat.add_sub_cancel, ← e]
          exact le_rfl
      · -- read the right child
        rw [evalWithAnswerFn_bind]
        obtain ⟨g1, g2, g3⟩ := gr x.r ir' (by rw [capr]; omega)
        rw [if_pos g1]
        let y : Half := ⟨x.l, (evalWithAnswerFn h (nr x.r)).2, x.s + 1,
          newP j x.l.es (evalWithAnswerFn h (nr x.r)).2.es x.s⟩
        have hy : HInv τ j tl tr d y := by
          refine ⟨il', g2, by simp only [y]; omega, by simp only [y]; omega,
            by simp only [y]; omega, ?_⟩
          show d ++ newP j _ _ x.s = found τ j (x.s + 1)
          rw [found_succ, ← e]
          congr 1
          refine newP_full j x.s _ _ (il ▸ inv_vals il') (ir ▸ inv_vals g2) ?_ ?_ ?_ ?_
          · omega
          · rw [g3]; omega
          · omega
          · omega
        obtain ⟨r1, r2, r3, r4, r5⟩ := ih y hy (by simp only [y]; omega)
        refine ⟨r1, r2, r3, fun h' => absurd hq h', fun _ => ?_⟩
        by_cases qy : y.q = []
        · obtain ⟨a, b⟩ := r5 qy
          exact ⟨by simp only [y] at a; omega, b⟩
        · rw [r4 qy]
          refine ⟨by simp only [y]; omega, ?_⟩
          simp only [y, Nat.add_sub_cancel, ← e]
          exact le_rfl
    · have e : evalWithAnswerFn h (fillP j nl nr (f + 1) x) = (true, x) := by
        unfold fillP
        rw [if_pos (by simpa using hq)]
        rfl
      rw [e]
      exact ⟨rfl, hx, hq, fun _ => rfl, fun e => absurd e hq⟩

theorem vals_append {c : Nat} {es : List Ent} (h : Vals τ c es) {e : Ent} (he : e.v = E τ c es.length) :
    Vals τ c (es ++ [e]) := by
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_or_ge k es.length with lt | ge
  · rw [List.getD_append _ _ _ _ lt]
    exact h k lt
  · rw [show k = es.length by omega, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    exact he

theorem vals_at {c : Nat} {st : St} (h : Vals τ c st.es) {k : Nat} (hk : k < st.es.length) :
    st.at' k = E τ c k := h k hk

theorem prefix_getD {L L' : List (Nat × Nat)} (h : L <+: L') {k : Nat} (hk : k < L.length) :
    L'.getD k (0, 0) = L.getD k (0, 0) := by
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (lt_of_lt_of_le hk h.length_le)]
  exact (h.getElem hk).symm

variable (T : List (Node × Node × Node))

theorem Q_tip {c : Nat} (hc : 412 ≤ c) (k : Nat) :
    Q τ T c k = tipQuery c k (T.getD (leafOf c) default) := by
  unfold Q; rw [if_pos hc]

theorem Q_join {c : Nat} (hc : c < 412) (k : Nat) :
    Q τ T c k = joinQuery c (E τ (2 * c) ((found τ c (capAt (2 * c) + capAt (2 * c + 1))).getD k (0, 0)).1)
      (E τ (2 * c + 1) ((found τ c (capAt (2 * c) + capAt (2 * c + 1))).getD k (0, 0)).2) := by
  unfold Q; rw [if_neg (by omega)]

theorem ev_hQuery (q : Query) : evalWithAnswerFn h (Alias29.Contest.hQuery q) = h q := rfl

variable (τ) in
/-- The hash answers the tape query of each entry by the tape. -/
def Fed : Prop := ∀ c k, 1 ≤ c → c < 824 → k < capAt c → h (Q τ T c k) = τ c k

variable (τ) in
/-- Every join has at least its cap of agreeing pairs over the full lists. -/
def Rich : Prop :=
  ∀ j, 1 ≤ j → j < 412 → capAt j ≤ (found τ j (capAt (2 * j) + capAt (2 * j + 1))).length

theorem nextP_grows (fed : Fed τ h T) (rich : Rich τ) : ∀ S : Shape, WF S → Grows τ h S (nextP T S)
  | .tip c, wf => by
    intro st hs hlt
    cases st with
    | join _ _ _ _ _ => exact hs.elim
    | tip es =>
      obtain ⟨l5, hv⟩ := hs
      change es.length < 5 at hlt
      have hq : h (tipQuery c es.length (T.getD (leafOf c) default)) = τ c es.length := by
        have := fed c es.length (by have := wf.1; omega) wf.2 (by rw [capAt_tip wf.1]; exact hlt)
        rwa [Q_tip T wf.1] at this
      have e : evalWithAnswerFn h (nextP T (.tip c) (.tip es)) =
          (true, .tip (es ++ [⟨merkleNodeOf (τ c es.length), 0, 0⟩])) := by
        simp only [nextP, if_pos hlt, tipP, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
          ev_hQuery, hq]
      rw [e]
      refine ⟨rfl, ⟨?_, vals_append hv rfl⟩, ?_⟩
      · show (es ++ _).length ≤ 5
        rw [List.length_append, List.length_singleton]; omega
      · show (es ++ _).length = es.length + 1
        rw [List.length_append, List.length_singleton]
  | .join j tl tr, wf => by
    obtain ⟨h1, h2, il, ir, wl, wr⟩ := wf
    have gl := nextP_grows fed rich tl wl
    have gr := nextP_grows fed rich tr wr
    intro st hs hlt
    cases st with
    | tip _ => exact hs.elim
    | join es l r s q =>
      obtain ⟨il', ir', ll, lr, hs', e, hv, hc, hmin⟩ := hs
      change es.length < capAt j at hlt
      have capl : tl.cap = capAt (2 * j) := by rw [cap_wf wl, il]
      have capr : tr.cap = capAt (2 * j + 1) := by rw [cap_wf wr, ir]
      have spec := fillP_spec h j h1 h2 tl tr wl wr il ir (nextP T tl) (nextP T tr) gl gr
        (es.map fun e => (e.li, e.ri)) (by rw [List.length_map]; have := rich j h1 h2; omega)
        (tl.cap + tr.cap) ⟨l, r, s, q⟩ ⟨il', ir', ll, lr, hs', e⟩ (by rw [capl, capr]; omega)
      simp only [nextP, if_pos hlt, evalWithAnswerFn_bind]
      generalize evalWithAnswerFn h (fillP j (nextP T tl) (nextP T tr) (tl.cap + tr.cap)
        ⟨l, r, s, q⟩) = y at spec
      obtain ⟨y1, ⟨yl, yr, yll, ylr, ys, ye⟩, yq, yold, ynew⟩ := spec
      obtain ⟨b, z⟩ := y
      simp only at y1 yl yr yll ylr ys ye yq yold ynew
      subst y1
      obtain ⟨zl, zr, zs, zq⟩ := z
      simp only at yl yr yll ylr ys ye yq yold ynew
      cases zq with
      | nil => exact absurd rfl yq
      | cons p q' =>
        -- the pair asked is the next tape pair
        have pf : found τ j zs = (es.map fun e => (e.li, e.ri)) ++ p :: q' := ye.symm
        have pmem : p ∈ found τ j zs := by rw [pf]; simp
        have pb := found_bounds j zs p pmem
        have pk : (found τ j (capAt (2 * j) + capAt (2 * j + 1))).getD es.length (0, 0) = p := by
          rw [prefix_getD (found_prefix j ys) (by rw [pf]; simp)]
          rw [pf, List.getD_append_right _ _ _ _ (by simp), List.length_map, Nat.sub_self]
          rfl
        have al : zl.at' p.1 = E τ (2 * j) p.1 := by
          have := inv_vals yl; rw [il] at this
          exact vals_at this (by omega)
        have ar : zr.at' p.2 = E τ (2 * j + 1) p.2 := by
          have := inv_vals yr; rw [ir] at this
          exact vals_at this (by omega)
        have hq : h (joinQuery j (zl.at' p.1) (zr.at' p.2)) = τ j es.length := by
          have := fed j es.length h1 (by omega) hlt
          rw [Q_join T h2, pk] at this
          rwa [al, ar]
        simp only [askP, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
          ev_hQuery, hq]
        refine ⟨trivial, ⟨yl, yr, yll, ylr, ys, ?_, vals_append hv rfl, ?_, ?_⟩, ?_⟩
        · simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
            List.singleton_append]
          exact pf.symm
        · rw [List.length_append, List.length_singleton]; omega
        · right
          rw [List.length_append, List.length_singleton]
          by_cases hq0 : q = []
          · have := (ynew hq0).2; rw [List.length_map] at this; omega
          · have := yold hq0
            simp only [Half.mk.injEq] at this
            obtain ⟨_, _, rfl, _⟩ := this
            rcases hmin with h0 | h0
            · -- no reads yet but a queued pair: impossible
              rw [h0] at pf
              simp [found_zero] at pf
            · omega
        · show (es ++ _).length = es.length + 1
          rw [List.length_append, List.length_singleton]

end Alias29.U2752.Top.Tape
