import Top2752RecoveryValid
import Top2752ScanNode

/-!
# Confluence and prefix-independence of the 2,752 HT3 recovery pass

Statement.

* `cleanHeap h T`: the pure bottom-up recovery heap `evalWithAnswerFn h (batchDown T 822 (fun _ => emptyNode))`.
* `preOutOf h H j`: the pre-filter output index list (`List.range 5` at tips `412 ≤ j < 824`,
  `(useB …).2` at joins `2 ≤ j < 412`).
* `moreB_closed_form`: `moreB` from any valid intermediate cursor `(es, s, q)` over completed child
  prefixes `X`, `Y` produces the exact list `((allStream j X Y (X.length + Y.length)).take n).map (mkEnt h j le re)`.
* `recover_confluence`: for any `x` with `evalWithAnswerFn h (firstPass T) = .retry x`, running
  `batchDown T 822` on the flattened `x` produces the exact same `es`, `done`, `use`, and `preOutOf`
  at every node `2 ≤ k < 824` (and hence the same `rootPick`) as `cleanHeap h T`.
* `cleanHeap_pairs_nodup` and `cleanHeap_es_le_bnd`: on `cleanHeap h T`, every join `2 ≤ j < 412`
  has duplicate-free input index pairs `(e.li, e.ri)` and `es.length ≤ bnd j = 2 * capAt j`.
* `cleanHeap_node_congr` and `cleanHeap_queries_preOut_congr`: at any join `1 ≤ j < 412` and child
  `c ∈ {2 * j, 2 * j + 1}`, the query list `nodeQueries T (cleanHeap h T) c` and `preOutOf h (cleanHeap h T) c`
  depend only on `T` and oracle answers at strict descendants `4 * j ≤ d < 824` (independent of
  oracle answers at `2 * j` and `2 * j + 1`).
-/

namespace Alias29.U2752.Top
open ShrincsGolf OracleComp
open Alias29.Images.FieldTree (Node merkleNodeOf)
set_option autoImplicit false
set_option maxRecDepth 64000

def pairOfEnt (e : Ent) : Nat × Nat := (e.li, e.ri)

def mkEnt (h : Hash) (j : Nat) (le re : List Ent) (p : Nat × Nat) : Ent :=
  evalWithAnswerFn h (askB j le re p)

def allStream (j : Nat) (X Y : List Ent) (S : Nat) : List (Nat × Nat) :=
  ((List.range S).map (newP j X Y)).flatten

def cleanHeap (h : Hash) (T : List (Node × Node × Node)) : Heap :=
  evalWithAnswerFn h (batchDown T 822 (fun _ => emptyNode))

def preOutOf (h : Hash) (H : Heap) (j : Nat) : List Nat :=
  if 412 ≤ j then List.range (H j).es.length
  else
    let L := H (2 * j)
    let R := H (2 * j + 1)
    let F := (H j).es.take (H j).done
    let ps := (pairsB j L.es R.es L.use R.use).take (capAt j)
    (evalWithAnswerFn h (useB j L.es R.es F ps F [])).2

def nodeQueries (T : List (Node × Node × Node)) (H : Heap) (c : Nat) : List Query :=
  if 412 ≤ c then
    (List.range (H c).es.length).map fun n => tipQuery c n (T.getD (leafOf c) default)
  else
    ((H c).es).map fun e => joinQuery c (atE (H (2 * c)).es e.li) (atE (H (2 * c + 1)).es e.ri)

/-! ### Closed form and `Nodup` of `allStream` and `moreB` -/

theorem allStream_zero (j : Nat) (X Y : List Ent) : allStream j X Y 0 = [] := rfl

theorem allStream_succ (j : Nat) (X Y : List Ent) (S : Nat) :
    allStream j X Y (S + 1) = allStream j X Y S ++ newP j X Y S := by
  simp [allStream, List.range_succ]

theorem allStream_prefix (j : Nat) (X Y : List Ent) {s S : Nat} (h : s ≤ S) :
    allStream j X Y s <+: allStream j X Y S := by
  induction S with
  | zero => rw [Nat.le_zero.mp h]
  | succ S ih =>
    rcases Nat.lt_or_eq_of_le h with hlt | rfl
    · rw [allStream_succ]
      exact (ih (by omega)).trans (List.prefix_append _ _)
    · exact List.prefix_refl _

def pairStep (p : Nat × Nat) : Nat :=
  if p.2 < p.1 then 2 * p.1 else 2 * p.2 + 1

theorem pairStep_of_mem_newP {j : Nat} {X Y : List Ent} {t : Nat} {p : Nat × Nat}
    (hp : p ∈ newP j X Y t) : pairStep p = t := by
  unfold newP at hp
  split_ifs at hp with hev
  · split at hp
    · exact absurd hp List.not_mem_nil
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have hr := List.mem_range.mp (List.mem_filter.mp hi).1
      have hlt : i < t / 2 := lt_of_lt_of_le hr (Nat.min_le_left _ _)
      unfold pairStep
      rw [if_pos hlt]
      omega
  · split at hp
    · exact absurd hp List.not_mem_nil
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have hr := List.mem_range.mp (List.mem_filter.mp hi).1
      have hle : i < t / 2 + 1 := lt_of_lt_of_le hr (Nat.min_le_left _ _)
      unfold pairStep
      rw [if_neg (by omega : ¬ t / 2 < i)]
      omega

theorem newP_nodup (j : Nat) (X Y : List Ent) (t : Nat) : (newP j X Y t).Nodup := by
  unfold newP
  split_ifs
  · split
    · exact List.nodup_nil
    · exact (List.nodup_range.filter _).map fun a b e => congrArg Prod.snd e
  · split
    · exact List.nodup_nil
    · exact (List.nodup_range.filter _).map fun a b e => congrArg Prod.fst e

theorem allStream_nodup (j : Nat) (X Y : List Ent) : ∀ S, (allStream j X Y S).Nodup
  | 0 => List.nodup_nil
  | S + 1 => by
    rw [allStream_succ, List.nodup_append]
    refine ⟨allStream_nodup j X Y S, newP_nodup j X Y S, ?_⟩
    intro a ha b hb e
    subst e
    have hs := pairStep_of_mem_newP hb
    unfold allStream at ha
    obtain ⟨l, hl, hmem⟩ := List.mem_flatten.mp ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
    have ht_lt := List.mem_range.mp ht
    have ht_eq := pairStep_of_mem_newP hmem
    omega

theorem mkEnt_prefix (h : Hash) (j : Nat) {le re le' re' : List Ent}
    (hl : le <+: le') (hr : re <+: re') {p : Nat × Nat}
    (h1 : p.1 < le.length) (h2 : p.2 < re.length) :
    mkEnt h j le' re' p = mkEnt h j le re p := by
  simp only [mkEnt, askB, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  rw [atE_prefix hl h1, atE_prefix hr h2]

theorem pairOfEnt_askB (h : Hash) (j : Nat) (le re : List Ent) (p : Nat × Nat) :
    pairOfEnt (evalWithAnswerFn h (askB j le re p)) = p := by
  simp [askB, pairOfEnt]

theorem pairOfEnt_mkEnt (h : Hash) (j : Nat) (le re : List Ent) (p : Nat × Nat) :
    pairOfEnt (mkEnt h j le re p) = p :=
  pairOfEnt_askB h j le re p

theorem askP_eq_mkEnt (h : Hash) (j : Nat) (l r : St) (p : Nat × Nat) :
    evalWithAnswerFn h (askP j l r p) = mkEnt h j l.es r.es p := by
  simp [askP, mkEnt, askB, St.at', atE]

theorem mkEnt_val (h : Hash) (j : Nat) (le re : List Ent) (p : Nat × Nat) :
    (mkEnt h j le re p).v = merkleNodeOf (h (joinQuery j (atE le p.1) (atE re p.2))) ∧
      (mkEnt h j le re p).li = p.1 ∧ (mkEnt h j le re p).ri = p.2 :=
  ⟨rfl, rfl, rfl⟩

theorem moreB_closed_form (h : Hash) (j n : Nat) (le re X Y : List Ent) :
    ∀ (fuel : Nat) (es : List Ent) (s : Nat) (q initP : List (Nat × Nat)),
      es.length ≤ n →
      s ≤ X.length + Y.length →
      (n - es.length) + (X.length + Y.length - s) ≤ fuel →
      es = initP.map (mkEnt h j le re) →
      initP ++ q = allStream j X Y s →
      evalWithAnswerFn h (moreB j n le re X Y fuel es s q) =
        ((allStream j X Y (X.length + Y.length)).take n).map (mkEnt h j le re)
  | 0, es, s, q, initP, hlen, hs, hfuel, hes, hstream => by
    simp only [moreB, evalWithAnswerFn_pure]
    have en : es.length = n := by omega
    have es_s : s = X.length + Y.length := by omega
    have plen : initP.length = n := by rw [hes, List.length_map] at en; exact en
    subst es_s
    rw [← hstream, ← plen, List.take_left, hes]
  | fuel + 1, es, s, q, initP, hlen, hs, hfuel, hes, hstream => by
    unfold moreB
    split
    · rename_i hge
      simp only [evalWithAnswerFn_pure]
      have en : es.length = n := by omega
      have plen : initP.length = n := by rw [hes, List.length_map] at en; exact en
      have hpf : initP <+: allStream j X Y (X.length + Y.length) := by
        have p1 : initP <+: allStream j X Y s := hstream ▸ List.prefix_append initP q
        exact p1.trans (allStream_prefix j X Y hs)
      obtain ⟨rest, hrest⟩ := hpf
      rw [← hrest, ← plen, List.take_left, hes]
    · rename_i hlt_n
      cases q with
      | cons p q' =>
        simp only [evalWithAnswerFn_bind]
        have hes' : es ++ [mkEnt h j le re p] = (initP ++ [p]).map (mkEnt h j le re) := by
          rw [hes, List.map_append, List.map_singleton]
        refine moreB_closed_form h j n le re X Y fuel (es ++ [mkEnt h j le re p]) s q'
          (initP ++ [p]) ?_ hs ?_ hes' ?_
        · rw [List.length_append, List.length_singleton]; omega
        · rw [List.length_append, List.length_singleton]; omega
        · rw [List.append_assoc]; exact hstream
      | nil =>
        rw [List.append_nil] at hstream
        dsimp only
        by_cases hs_lt : s < X.length + Y.length
        · rw [if_pos hs_lt]
          refine moreB_closed_form h j n le re X Y fuel es (s + 1) (newP j X Y s) initP
            hlen (by omega) (by omega) hes ?_
          rw [hstream, ← allStream_succ]
        · rw [if_neg hs_lt]
          simp only [evalWithAnswerFn_pure]
          have es_s : s = X.length + Y.length := by omega
          subst es_s
          have plen : initP.length ≤ n := by rw [hes, List.length_map] at hlen; exact hlen
          rw [← hstream, List.take_of_length_le plen, hes]

attribute [irreducible] mkEnt

/-! ### Exact first-pass stream invariant `St.StreamWf` -/

theorem newP_prefix_eq (j t : Nat) {l r X Y : List Ent}
    (hl : l <+: X) (hr : r <+: Y)
    (bl : (t + 2) / 2 ≤ l.length) (br : (t + 1) / 2 ≤ r.length) :
    newP j l r t = newP j X Y t := by
  have xl := hl.length_le
  have yl := hr.length_le
  unfold newP
  split_ifs with hev
  · have hlt_l : t / 2 < l.length := by omega
    have hlt_x : t / 2 < X.length := by omega
    rw [List.getElem?_eq_getElem hlt_l, List.getElem?_eq_getElem hlt_x, hl.getElem hlt_l]
    dsimp only
    rw [min_eq_left (by omega : t / 2 ≤ r.length), min_eq_left (by omega : t / 2 ≤ Y.length)]
    congr 1
    apply List.filter_congr
    intro i hi
    rw [List.mem_range] at hi
    have hir : i < r.length := by omega
    have hiy : i < Y.length := by omega
    rw [List.getD_eq_getElem _ _ hir, List.getD_eq_getElem _ _ hiy, hr.getElem hir]
  · have hlt_r : t / 2 < r.length := by omega
    have hlt_y : t / 2 < Y.length := by omega
    rw [List.getElem?_eq_getElem hlt_r, List.getElem?_eq_getElem hlt_y, hr.getElem hlt_r]
    dsimp only
    rw [min_eq_left (by omega : t / 2 + 1 ≤ l.length), min_eq_left (by omega : t / 2 + 1 ≤ X.length)]
    congr 1
    apply List.filter_congr
    intro i hi
    rw [List.mem_range] at hi
    have hil : i < l.length := by omega
    have hix : i < X.length := by omega
    rw [List.getD_eq_getElem _ _ hil, List.getD_eq_getElem _ _ hix, hl.getElem hil]

theorem allStream_prefix_eq (j s : Nat) {l r X Y : List Ent}
    (hl : l <+: X) (hr : r <+: Y)
    (ll : l.length = (s + 1) / 2) (lr : r.length = s / 2) :
    allStream j l r s = allStream j X Y s := by
  unfold allStream
  congr 1
  apply List.map_congr_left
  intro t ht
  have hlt := List.mem_range.mp ht
  exact newP_prefix_eq j t hl hr (by omega) (by omega)

def TipExact (h : Hash) (T : List (Node × Node × Node)) (j : Nat) (es : List Ent) : Prop :=
  es.length ≤ 5 ∧ ∀ (i : Nat) (hi : i < es.length),
    es[i]'hi = ⟨merkleNodeOf (h (tipQuery j i (T.getD (leafOf j) default))), 0, 0⟩

def St.StreamWf (h : Hash) (T : List (Node × Node × Node)) : Shape → St → Prop
  | .tip j, .tip es => TipExact h T j es
  | .join j sl sr, .join es l r s q =>
    St.StreamWf h T sl l ∧ St.StreamWf h T sr r ∧
      es.length ≤ capAt j ∧
      l.es.length = (s + 1) / 2 ∧ r.es.length = s / 2 ∧
      es = (es.map pairOfEnt).map (mkEnt h j l.es r.es) ∧
      es.map pairOfEnt ++ q = allStream j l.es r.es s
  | _, _ => False

theorem init_es (S : Shape) : (St.init S).es = [] := by
  cases S <;> rfl

theorem init_streamWf (h : Hash) (T : List (Node × Node × Node)) :
    ∀ S : Shape, St.StreamWf h T S (St.init S)
  | .tip _ => ⟨Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | .join _ l r =>
    ⟨init_streamWf h T l, init_streamWf h T r, Nat.zero_le _,
      by simp [init_es], by simp [init_es], rfl, rfl⟩

def StreamStep (h : Hash) (T : List (Node × Node × Node)) (S : Shape)
    (n : St → OracleComp HashSpec (Bool × St)) : Prop :=
  ∀ st, St.StreamWf h T S st →
    let y := evalWithAnswerFn h (n st)
    St.StreamWf h T S y.2 ∧ st.es <+: y.2.es ∧
      y.2.es.length = st.es.length + (if y.1 then 1 else 0)

def HalfStream (h : Hash) (T : List (Node × Node × Node)) (j : Nat) (sl sr : Shape)
    (es : List Ent) (x : Half) : Prop :=
  St.StreamWf h T sl x.l ∧ St.StreamWf h T sr x.r ∧
    x.l.es.length = (x.s + 1) / 2 ∧ x.r.es.length = x.s / 2 ∧
    es = (es.map pairOfEnt).map (mkEnt h j x.l.es x.r.es) ∧
    es.map pairOfEnt ++ x.q = allStream j x.l.es x.r.es x.s

theorem allStream_bounds (j S : Nat) (X Y : List Ent) :
    ∀ p ∈ allStream j X Y S, p.1 < X.length ∧ p.2 < Y.length := by
  intro p hp
  unfold allStream at hp
  obtain ⟨l, hl, hm⟩ := List.mem_flatten.mp hp
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hl
  exact newP_bounds j X Y t p hm

theorem fillP_stream (h : Hash) (T : List (Node × Node × Node)) (j : Nat) (sl sr : Shape)
    (nl nr : St → OracleComp HashSpec (Bool × St))
    (kl : StreamStep h T sl nl) (kr : StreamStep h T sr nr) :
    ∀ (f : Nat) (es : List Ent) (x : Half), HalfStream h T j sl sr es x →
      let y := evalWithAnswerFn h (fillP j nl nr f x)
      HalfStream h T j sl sr es y.2 ∧ x.l.es <+: y.2.l.es ∧ x.r.es <+: y.2.r.es
  | 0, _, x, hx => ⟨hx, List.prefix_refl _, List.prefix_refl _⟩
  | f + 1, es, x, hx => by
    obtain ⟨wl, wr, ll, lr, hes, hstream⟩ := hx
    unfold fillP
    split
    · exact ⟨⟨wl, wr, ll, lr, hes, hstream⟩, List.prefix_refl _, List.prefix_refl _⟩
    · rename_i hq
      have qe : x.q = [] := by simpa using hq
      split
      · rename_i hev
        simp only [evalWithAnswerFn_bind]
        obtain ⟨wl', pfl, lenl⟩ := kl x.l wl
        generalize evalWithAnswerFn h (nl x.l) = y at wl' pfl lenl
        have hes' : es = (es.map pairOfEnt).map (mkEnt h j y.2.es x.r.es) := by
          conv_lhs => rw [hes]
          apply List.map_congr_left
          intro p hp
          have hm : p ∈ allStream j x.l.es x.r.es x.s := by
            rw [← hstream]; exact List.mem_append_left _ hp
          obtain ⟨b1, b2⟩ := allStream_bounds j x.s x.l.es x.r.es p hm
          exact (mkEnt_prefix h j pfl (List.prefix_refl _) b1 b2).symm
        have hstr_eq : allStream j x.l.es x.r.es x.s = allStream j y.2.es x.r.es x.s :=
          allStream_prefix_eq j x.s pfl (List.prefix_refl _) ll lr
        split
        · rename_i hy1
          rw [if_pos hy1] at lenl
          have ll' : y.2.es.length = (x.s + 1 + 1) / 2 := by omega
          have lr' : x.r.es.length = (x.s + 1) / 2 := by omega
          have hstream' : es.map pairOfEnt ++ newP j y.2.es x.r.es x.s =
              allStream j y.2.es x.r.es (x.s + 1) := by
            rw [qe, List.append_nil] at hstream
            rw [allStream_succ, ← hstr_eq, ← hstream]
          obtain ⟨g, p1, p2⟩ := fillP_stream h T j sl sr nl nr kl kr f es
            ⟨y.2, x.r, x.s + 1, newP j y.2.es x.r.es x.s⟩ ⟨wl', wr, ll', lr', hes', hstream'⟩
          exact ⟨g, pfl.trans p1, p2⟩
        · rename_i hy1
          simp only [evalWithAnswerFn_pure]
          rw [if_neg hy1, Nat.add_zero] at lenl
          have eq_l : y.2.es = x.l.es := by
            obtain ⟨rest, hrest⟩ := pfl
            have : rest = [] := List.eq_nil_of_length_eq_zero (by
              rw [← hrest, List.length_append] at lenl; omega)
            rw [← hrest, this, List.append_nil]
          refine ⟨⟨wl', wr, ?_, lr, ?_, ?_⟩, pfl, List.prefix_refl _⟩
          · dsimp only; rw [eq_l]; exact ll
          · dsimp only; rw [eq_l]; exact hes
          · dsimp only; rw [eq_l]; exact hstream
      · rename_i hodd
        simp only [evalWithAnswerFn_bind]
        obtain ⟨wr', pfr, lenr⟩ := kr x.r wr
        generalize evalWithAnswerFn h (nr x.r) = y at wr' pfr lenr
        have hes' : es = (es.map pairOfEnt).map (mkEnt h j x.l.es y.2.es) := by
          conv_lhs => rw [hes]
          apply List.map_congr_left
          intro p hp
          have hm : p ∈ allStream j x.l.es x.r.es x.s := by
            rw [← hstream]; exact List.mem_append_left _ hp
          obtain ⟨b1, b2⟩ := allStream_bounds j x.s x.l.es x.r.es p hm
          exact (mkEnt_prefix h j (List.prefix_refl _) pfr b1 b2).symm
        have hstr_eq : allStream j x.l.es x.r.es x.s = allStream j x.l.es y.2.es x.s :=
          allStream_prefix_eq j x.s (List.prefix_refl _) pfr ll lr
        split
        · rename_i hy1
          rw [if_pos hy1] at lenr
          have ll' : x.l.es.length = (x.s + 1 + 1) / 2 := by omega
          have lr' : y.2.es.length = (x.s + 1) / 2 := by omega
          have hstream' : es.map pairOfEnt ++ newP j x.l.es y.2.es x.s =
              allStream j x.l.es y.2.es (x.s + 1) := by
            rw [qe, List.append_nil] at hstream
            rw [allStream_succ, ← hstr_eq, ← hstream]
          obtain ⟨g, p1, p2⟩ := fillP_stream h T j sl sr nl nr kl kr f es
            ⟨x.l, y.2, x.s + 1, newP j x.l.es y.2.es x.s⟩ ⟨wl, wr', ll', lr', hes', hstream'⟩
          exact ⟨g, p1, pfr.trans p2⟩
        · rename_i hy1
          simp only [evalWithAnswerFn_pure]
          rw [if_neg hy1, Nat.add_zero] at lenr
          have eq_r : y.2.es = x.r.es := by
            obtain ⟨rest, hrest⟩ := pfr
            have : rest = [] := List.eq_nil_of_length_eq_zero (by
              rw [← hrest, List.length_append] at lenr; omega)
            rw [← hrest, this, List.append_nil]
          refine ⟨⟨wl, wr', ll, ?_, ?_, ?_⟩, List.prefix_refl _, pfr⟩
          · dsimp only; rw [eq_r]; exact lr
          · dsimp only; rw [eq_r]; exact hes
          · dsimp only; rw [eq_r]; exact hstream

theorem nextP_stream (h : Hash) (T : List (Node × Node × Node)) :
    ∀ S : Shape, StreamStep h T S (nextP T S)
  | .tip j => by
    intro st hs
    cases st with
    | join _ _ _ _ _ => exact absurd hs (by simp [St.StreamWf])
    | tip es =>
      unfold nextP
      split
      · rename_i hlt
        simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        set e : Ent := evalWithAnswerFn h (tipP T j es.length)
        refine ⟨⟨by rw [List.length_append, List.length_singleton]; omega, ?_⟩,
          List.prefix_append es [e], by simp [St.es]⟩
        intro i hi
        by_cases h1 : i < es.length
        · rw [List.getElem_append_left h1]; exact hs.2 i h1
        · have heq : i = es.length := by
            rw [List.length_append, List.length_singleton] at hi; omega
          subst heq
          rw [List.getElem_append_right le_rfl]
          simp only [Nat.sub_self, List.getElem_cons_zero]
          rfl
      · simp only [evalWithAnswerFn_pure]
        exact ⟨hs, List.prefix_refl _, by simp [St.es]⟩
  | .join j tl tr => by
    have kl := nextP_stream h T tl
    have kr := nextP_stream h T tr
    intro st hs
    cases st with
    | tip _ => exact absurd hs (by simp [St.StreamWf])
    | join es l r s q =>
      obtain ⟨wl, wr, hcap, ll, lr, hes, hstream⟩ := hs
      unfold nextP
      split
      · rename_i hlt_cap
        simp only [evalWithAnswerFn_bind]
        obtain ⟨⟨wl', wr', ll', lr', hes', hstream'⟩, _, _⟩ :=
          fillP_stream h T j tl tr (nextP T tl) (nextP T tr) kl kr (tl.cap + tr.cap) es
            ⟨l, r, s, q⟩ ⟨wl, wr, ll, lr, hes, hstream⟩
        generalize evalWithAnswerFn h (fillP j (nextP T tl) (nextP T tr) (tl.cap + tr.cap)
          ⟨l, r, s, q⟩) = x at wl' wr' ll' lr' hes' hstream'
        obtain ⟨bb, y⟩ := x
        cases bb with
        | false =>
          simp only [evalWithAnswerFn_pure]
          exact ⟨⟨wl', wr', hcap, ll', lr', hes', hstream'⟩, List.prefix_refl _, by simp [St.es]⟩
        | true =>
          cases hq : y.q with
          | nil =>
            simp only [evalWithAnswerFn_pure]
            rw [hq] at hstream'
            exact ⟨⟨wl', wr', hcap, ll', lr', hes', hstream'⟩, List.prefix_refl _, by simp [St.es]⟩
          | cons p q' =>
            simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
            set e : Ent := evalWithAnswerFn h (askP j y.l y.r p)
            have he_mk : e = mkEnt h j y.l.es y.r.es p := askP_eq_mkEnt h j y.l y.r p
            have hp_pair : pairOfEnt e = p := by
              rw [he_mk]; exact pairOfEnt_mkEnt h j y.l.es y.r.es p
            refine ⟨⟨wl', wr', ?_, ll', lr', ?_, ?_⟩, List.prefix_append es [e], by simp [St.es]⟩
            · rw [List.length_append, List.length_singleton]; omega
            · rw [List.map_append, List.map_singleton, hp_pair, List.map_append,
                List.map_singleton, ← he_mk, ← hes']
            · rw [List.map_append, List.map_singleton, hp_pair, List.append_assoc]
              simpa [hq] using hstream'
      · simp only [evalWithAnswerFn_pure]
        exact ⟨⟨wl, wr, hcap, ll, lr, hes, hstream⟩, List.prefix_refl _, by simp [St.es]⟩

/-! ### Flattened stream invariant and confluence with `cleanHeap` -/

def StreamNodeWf (h : Hash) (T : List (Node × Node × Node)) (H : Heap) (j : Nat) : Prop :=
  if 412 ≤ j then TipExact h T j (H j).es
  else
    (H j).es.length ≤ capAt j ∧
      (H (2 * j)).es.length = ((H j).s + 1) / 2 ∧
      (H (2 * j + 1)).es.length = (H j).s / 2 ∧
      (H j).es = ((H j).es.map pairOfEnt).map (mkEnt h j (H (2 * j)).es (H (2 * j + 1)).es) ∧
      (H j).es.map pairOfEnt ++ (H j).q = allStream j (H (2 * j)).es (H (2 * j + 1)).es (H j).s

theorem streamWf_to_wf (h : Hash) (T : List (Node × Node × Node)) :
    ∀ (S : Shape) (st : St), St.StreamWf h T S st → St.Wf h T S st
  | .tip j, .tip es, hs => ⟨hs.1, fun i hi => by rw [hs.2 i hi]⟩
  | .tip _, .join _ _ _ _ _, hs => absurd hs (by simp [St.StreamWf])
  | .join _ _ _, .tip _, hs => absurd hs (by simp [St.StreamWf])
  | .join j sl sr, .join es l r s q, hs => by
    obtain ⟨wl, wr, _, _, _, hes, hstream⟩ := hs
    have all_ok : ∀ p ∈ allStream j l.es r.es s, PairOk j l r p := by
      intro p hp
      unfold allStream at hp
      obtain ⟨u, hu, hm⟩ := List.mem_flatten.mp hp
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hu
      exact newP_ok j l r t p hm
    refine ⟨streamWf_to_wf h T sl l wl, streamWf_to_wf h T sr r wr, ?_, ?_⟩
    · intro e he
      have hm : pairOfEnt e ∈ allStream j l.es r.es s := by
        rw [← hstream]; exact List.mem_append_left _ (List.mem_map_of_mem he)
      have po := all_ok (pairOfEnt e) hm
      have ev : e.v = merkleNodeOf (h (joinQuery j (l.at' e.li) (r.at' e.ri))) := by
        have : e ∈ (es.map pairOfEnt).map (mkEnt h j l.es r.es) := hes ▸ he
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp this
        obtain ⟨hv, hli, hri⟩ := mkEnt_val h j l.es r.es p
        rw [hv, hli, hri]
        rfl
      exact ⟨po, ev⟩
    · intro p hp
      exact all_ok p (by rw [← hstream]; exact List.mem_append_right _ hp)

theorem streamNodeWf_congr {h : Hash} {T : List (Node × Node × Node)} {H H' : Heap} {j : Nat}
    (ej : H' j = H j) (el : (H' (2 * j)).es = (H (2 * j)).es)
    (er : (H' (2 * j + 1)).es = (H (2 * j + 1)).es)
    (hw : StreamNodeWf h T H j) : StreamNodeWf h T H' j := by
  unfold StreamNodeWf at hw ⊢
  rw [ej, el, er]
  exact hw

theorem empty_streamNodeWf (h : Hash) (T : List (Node × Node × Node)) (H : Heap) (j : Nat)
    (hj : H j = emptyNode) (hl : (H (2 * j)).es = []) (hr : (H (2 * j + 1)).es = []) :
    StreamNodeWf h T H j := by
  unfold StreamNodeWf
  rw [hj]
  split
  · exact ⟨Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  · rw [hl, hr]
    exact ⟨Nat.zero_le _, rfl, rfl, rfl, rfl⟩

theorem flatten_streamNodeWf (h : Hash) (T : List (Node × Node × Node)) :
    ∀ (f j : Nat) (st : St) (H : Heap),
      1 ≤ j → 412 ≤ 2 ^ f * j → St.StreamWf h T (shape f j) st →
      ∀ k ∈ (shape f j).nodes, StreamNodeWf h T (flatten (shape f j) st H) k
  | 0, j, st, H, _, hpow, hs, k, hk => by
    have hj : 412 ≤ j := by simpa using hpow
    simp only [shape, Shape.nodes, List.mem_singleton] at hs hk ⊢
    subst k
    cases st with
    | join _ _ _ _ _ => exact absurd hs (by simp [St.StreamWf])
    | tip es =>
      simp only [flatten, setH, ↓reduceIte, StreamNodeWf, if_pos hj]
      exact hs
  | f + 1, j, st, H, hj1, hpow, hs, k, hk => by
    by_cases hlt : j < 412
    · have hs' : St.StreamWf h T (.join j (shape f (2 * j)) (shape f (2 * j + 1))) st := by
        simpa [shape, hlt] using hs
      cases st with
      | tip _ => exact absurd hs' (by simp [St.StreamWf])
      | join es l r s q =>
        obtain ⟨wl, wr, hcap, ll, lr, hes, hstream⟩ := hs'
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
            exact flatten_root_es h T f (2 * j) l H1 (by omega)
              (streamWf_to_wf h T _ _ wl)
          have hr3 : (flatten (shape f (2 * j + 1)) r H2 (2 * j + 1)).es = r.es :=
            flatten_root_es h T f (2 * j + 1) r H2 (by omega)
              (streamWf_to_wf h T _ _ wr)
          unfold StreamNodeWf
          rw [if_neg (by omega : ¬ 412 ≤ j), hj3, hl3, hr3]
          exact ⟨hcap, ll, lr, hes, hstream⟩
        · have w2 := flatten_streamNodeWf h T f (2 * j) l H1 (by omega) powL wl k hkl
          have out_k : k ∉ (shape f (2 * j + 1)).nodes := fun m => disj k hkl k m rfl
          by_cases hk412 : 412 ≤ k
          · unfold StreamNodeWf at w2 ⊢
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
            exact streamNodeWf_congr
              (flatten_outside _ _ _ k out_k)
              (by rw [flatten_outside _ _ _ (2 * k) out_2k])
              (by rw [flatten_outside _ _ _ (2 * k + 1) out_2k1]) w2
        · exact flatten_streamNodeWf h T f (2 * j + 1) r H2 (by omega) powR wr k hkr
    · have hj412 : 412 ≤ j := by omega
      have hs' : St.StreamWf h T (.tip j) st := by simpa [shape, hlt] using hs
      rw [nodes_shape_succ, if_neg hlt, List.mem_singleton] at hk
      subst k
      have hsh : shape (f + 1) j = .tip j := by simp [shape, hlt]
      rw [hsh]
      cases st with
      | join _ _ _ _ _ => exact absurd hs' (by simp [St.StreamWf])
      | tip es =>
        simp only [flatten, setH, ↓reduceIte, StreamNodeWf, if_pos hj412]
        exact hs'

theorem root_nodes_cover : ∀ k, 2 ≤ k → k < 824 → k ∈ rootShapes.1.nodes ++ rootShapes.2.nodes := by
  let L := rootShapes.1.nodes ++ rootShapes.2.nodes
  have sub : L.toFinset ⊆ Finset.Ico 2 824 := fun k hk =>
    Finset.mem_Ico.mpr (root_nodes.2 k (List.mem_toFinset.mp hk))
  have len : L.length = 822 := by
    unfold L
    decide +kernel
  have eq : L.toFinset = Finset.Ico 2 824 := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [List.toFinset_card_of_nodup root_nodes.1, Nat.card_Ico, len]
  intro k lo hi
  exact List.mem_toFinset.mp (eq.symm ▸ Finset.mem_Ico.mpr ⟨lo,hi⟩ : k ∈ L.toFinset)

#print axioms root_nodes_cover

theorem flatten_root_streamNodeWf (h : Hash) (T : List (Node × Node × Node)) {x : Half}
    (hl : St.StreamWf h T rootShapes.1 x.l) (hr : St.StreamWf h T rootShapes.2 x.r) :
    ∀ k, 2 ≤ k → k < 824 →
      StreamNodeWf h T (flatten rootShapes.2 x.r (flatten rootShapes.1 x.l fun _ => emptyNode)) k := by
  let H0 : Heap := fun _ => emptyNode
  let H1 : Heap := flatten rootShapes.1 x.l H0
  obtain ⟨nd, _⟩ := root_nodes
  rw [List.nodup_append] at nd
  obtain ⟨_, _, disj⟩ := nd
  intro k hk2 hk824
  rcases List.mem_append.mp (root_nodes_cover k hk2 hk824) with hkl | hkr
  · have out_k : k ∉ rootShapes.2.nodes := fun m => disj k hkl k m rfl
    have w1 := flatten_streamNodeWf h T 9 2 x.l H0 (by decide) (by decide) hl k hkl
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
    exact streamNodeWf_congr
      (flatten_outside _ _ _ k out_k)
      (by rw [flatten_outside _ _ _ (2 * k) out_2k])
      (by rw [flatten_outside _ _ _ (2 * k + 1) out_2k1]) w1
  · exact flatten_streamNodeWf h T 9 3 x.r H1 (by decide) (by decide) hr k hkr

theorem tipsB_exact_eq (h : Hash) (T : List (Node × Node × Node)) (j : Nat) :
    ∀ (m : Nat) (es : List Ent), es.length + m = 5 → TipExact h T j es →
      evalWithAnswerFn h (tipsB T j m es) =
        (List.range 5).map fun n =>
          ⟨merkleNodeOf (h (tipQuery j n (T.getD (leafOf j) default))), 0, 0⟩
  | 0, es, hlen, hw => by
    simp only [tipsB, evalWithAnswerFn_pure]
    have l5 : es.length = 5 := by omega
    refine List.ext_getElem (by simp [l5]) fun i hi1 hi2 => ?_
    rw [List.getElem_map, List.getElem_range]
    exact hw.2 i hi1
  | m + 1, es, hlen, hw => by
    simp only [tipsB, evalWithAnswerFn_bind]
    set e : Ent := evalWithAnswerFn h (tipP T j es.length)
    have hw1 : TipExact h T j (es ++ [e]) := by
      refine ⟨by rw [List.length_append, List.length_singleton]; omega, fun i hi => ?_⟩
      by_cases hlt : i < es.length
      · rw [List.getElem_append_left hlt]; exact hw.2 i hlt
      · have heq : i = es.length := by
          rw [List.length_append, List.length_singleton] at hi; omega
        subst heq
        rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        rfl
    exact tipsB_exact_eq h T j m (es ++ [e])
      (by rw [List.length_append, List.length_singleton]; omega) hw1

def SameData (a b : NodeB) : Prop :=
  a.es = b.es ∧ a.done = b.done ∧ a.use = b.use

theorem batchNode_confluence (h : Hash) (T : List (Node × Node × Node)) {j : Nat}
    {H0 H C : Heap} (hj2 : 2 ≤ j) (hj824 : j < 824)
    (hw : StreamNodeWf h T H0 j) (hcur : H j = H0 j) (hccur : C j = emptyNode)
    (hdone : ∀ k, j < k → k < 824 →
      (H0 k).es <+: (H k).es.take (H k).done ∧ (H k).done ≤ (H k).es.length ∧
        SameData (H k) (C k)) :
    let H' := evalWithAnswerFn h (batchNode T j H)
    let C' := evalWithAnswerFn h (batchNode T j C)
    (H0 j).es <+: (H' j).es.take (H' j).done ∧ (H' j).done ≤ (H' j).es.length ∧
      SameData (H' j) (C' j) := by
  by_cases htip : 412 ≤ j
  · unfold StreamNodeWf at hw
    rw [if_pos htip] at hw
    unfold batchNode
    rw [if_pos htip, if_pos htip]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, hcur, hccur]
    have eH := tipsB_exact_eq h T j (5 - (H0 j).es.length) (H0 j).es (by have := hw.1; omega) hw
    have eC := tipsB_exact_eq h T j 5 [] rfl
      ⟨Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    rw [show 5 - emptyNode.es.length = 5 from rfl, show emptyNode.es = [] from rfl, eH, eC]
    set full5 := (List.range 5).map fun n =>
      (⟨merkleNodeOf (h (tipQuery j n (T.getD (leafOf j) default))), 0, 0⟩ : Ent)
    simp only [setH, ↓reduceIte, List.take_length]
    refine ⟨?_, le_rfl, rfl, rfl, rfl⟩
    rw [List.prefix_iff_eq_take]
    refine List.ext_getElem (by simp [full5, hw.1]) fun i hi1 hi2 => ?_
    rw [hw.2 i hi1, List.getElem_take, List.getElem_map, List.getElem_range]
  · have hj412 : j < 412 := by omega
    unfold StreamNodeWf at hw
    rw [if_neg htip] at hw
    obtain ⟨hcap, ll, lr, hes, hstream⟩ := hw
    obtain ⟨pfl, bndl, eqL⟩ := hdone (2 * j) (by omega) (by omega)
    obtain ⟨pfr, bndr, eqR⟩ := hdone (2 * j + 1) (by omega) (by omega)
    unfold batchNode
    rw [if_neg htip, if_neg htip]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, hcur, hccur]
    set L := H (2 * j)
    set R := H (2 * j + 1)
    set X := L.es.take L.done
    set Y := R.es.take R.done
    have hXlen : X.length = L.done := by simp [X, bndl]
    have hYlen : Y.length = R.done := by simp [Y, bndr]
    have hs_le : (H0 j).s ≤ X.length + Y.length := by
      have lx := pfl.length_le
      have ly := pfr.length_le
      omega
    have pfl_es : (H0 (2 * j)).es <+: L.es := pfl.trans (List.take_prefix _ _)
    have pfr_es : (H0 (2 * j + 1)).es <+: R.es := pfr.trans (List.take_prefix _ _)
    have hes_LR : (H0 j).es = ((H0 j).es.map pairOfEnt).map (mkEnt h j L.es R.es) := by
      conv_lhs => rw [hes]
      apply List.map_congr_left
      intro p hp
      have hm : p ∈ allStream j (H0 (2 * j)).es (H0 (2 * j + 1)).es (H0 j).s := by
        rw [← hstream]; exact List.mem_append_left _ hp
      obtain ⟨b1, b2⟩ := allStream_bounds j (H0 j).s _ _ p hm
      exact (mkEnt_prefix h j pfl_es pfr_es b1 b2).symm
    have hstream_XY : (H0 j).es.map pairOfEnt ++ (H0 j).q = allStream j X Y (H0 j).s :=
      hstream.trans (allStream_prefix_eq j (H0 j).s pfl pfr ll lr)
    have fH := moreB_closed_form h j (capAt j) L.es R.es X Y
      (capAt j + L.done + R.done) (H0 j).es (H0 j).s (H0 j).q ((H0 j).es.map pairOfEnt)
      hcap hs_le (by omega) hes_LR hstream_XY
    have eqCL : (C (2 * j)).es = L.es ∧ (C (2 * j)).done = L.done ∧ (C (2 * j)).use = L.use :=
      ⟨eqL.1.symm, eqL.2.1.symm, eqL.2.2.symm⟩
    have eqCR : (C (2 * j + 1)).es = R.es ∧ (C (2 * j + 1)).done = R.done ∧
        (C (2 * j + 1)).use = R.use :=
      ⟨eqR.1.symm, eqR.2.1.symm, eqR.2.2.symm⟩
    rw [eqCL.1, eqCL.2.1, eqCL.2.2, eqCR.1, eqCR.2.1, eqCR.2.2]
    have fC := moreB_closed_form h j (capAt j) L.es R.es X Y
      (capAt j + L.done + R.done) [] 0 [] []
      (Nat.zero_le _) (Nat.zero_le _) (by omega) rfl rfl
    rw [show emptyNode.es = [] from rfl, show emptyNode.s = 0 from rfl,
      show emptyNode.q = [] from rfl, fH, fC]
    set F := ((allStream j X Y (X.length + Y.length)).take (capAt j)).map (mkEnt h j L.es R.es)
    set ps := (pairsB j L.es R.es L.use R.use).take (capAt j)
    have use_pf : ∀ (ps' : List (Nat × Nat)) (es' : List Ent) (out' : List Nat),
        es' <+: (evalWithAnswerFn h (useB j L.es R.es F ps' es' out')).1 := by
      intro ps'
      induction ps' with
      | nil => intros; exact List.prefix_refl _
      | cons p' rest ih =>
        intro es' out'
        unfold useB
        split
        · exact ih es' _
        · simp only [evalWithAnswerFn_bind]
          exact (List.prefix_append es' _).trans (ih _ _)
    have pfU := use_pf ps F []
    generalize evalWithAnswerFn h (useB j L.es R.es F ps F []) = r at pfU
    simp only [setH, ↓reduceIte]
    have take_F : r.1.take F.length = F := by
      obtain ⟨ext, hext⟩ := pfU
      rw [← hext, List.take_left]
    rw [take_F]
    refine ⟨?_, pfU.length_le, rfl, rfl, rfl⟩
    have p_init : (H0 j).es.map pairOfEnt <+: (allStream j X Y (X.length + Y.length)).take (capAt j) := by
      have p1 : (H0 j).es.map pairOfEnt <+: allStream j X Y (X.length + Y.length) :=
        (hstream_XY ▸ List.prefix_append _ _).trans (allStream_prefix j X Y hs_le)
      obtain ⟨tail, htail⟩ := p1
      have hlen_p : ((H0 j).es.map pairOfEnt).length ≤ capAt j := by
        rw [List.length_map]; exact hcap
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlen_p
      rw [← htail, hd, List.take_append, List.take_of_length_le (Nat.le_add_right _ _)]
      exact List.prefix_append _ _
    rw [hes_LR]
    exact p_init.map (mkEnt h j L.es R.es)

theorem batchDown_confluence (h : Hash) (T : List (Node × Node × Node)) (H0 : Heap)
    (hw : ∀ k, 2 ≤ k → k < 824 → StreamNodeWf h T H0 k) :
    ∀ (n : Nat) (H C : Heap), n ≤ 822 →
      (∀ k, 2 ≤ k → k < n + 2 → H k = H0 k ∧ C k = emptyNode) →
      (∀ k, n + 2 ≤ k → k < 824 →
        (H0 k).es <+: (H k).es.take (H k).done ∧ (H k).done ≤ (H k).es.length ∧
          SameData (H k) (C k)) →
      ∀ k, 2 ≤ k → k < 824 →
        SameData (evalWithAnswerFn h (batchDown T n H) k) (evalWithAnswerFn h (batchDown T n C) k)
  | 0, H, C, _, _, hdone => by
    intro k hk2 hk824
    exact (hdone k hk2 hk824).2.2
  | n + 1, H, C, hn, hpend, hdone => by
    simp only [batchDown, evalWithAnswerFn_bind]
    have j_lo : 2 ≤ n + 2 := by omega
    have j_hi : n + 2 < 824 := by omega
    obtain ⟨hpH, hpC⟩ := hpend (n + 2) j_lo (by omega)
    have step := batchNode_confluence h T j_lo j_hi (hw (n + 2) j_lo j_hi) hpH hpC
      (fun k hgt hlt => hdone k (by omega) hlt)
    refine batchDown_confluence h T H0 hw n
      (evalWithAnswerFn h (batchNode T (n + 2) H))
      (evalWithAnswerFn h (batchNode T (n + 2) C)) (by omega) ?_ ?_
    · intro k hk2 hlt
      rw [batchNode_other h T (n + 2) H k (by omega), batchNode_other h T (n + 2) C k (by omega)]
      exact hpend k hk2 (by omega)
    · intro k hge hlt
      by_cases heq : k = n + 2
      · subst heq; exact step
      · rw [batchNode_other h T (n + 2) H k (by omega), batchNode_other h T (n + 2) C k (by omega)]
        exact hdone k (by omega) hlt

theorem preOutOf_congr (h : Hash) {H C : Heap}
    (hs : ∀ k, 2 ≤ k → k < 824 → SameData (H k) (C k)) {j : Nat} (hj2 : 2 ≤ j) (hj824 : j < 824) :
    preOutOf h H j = preOutOf h C j := by
  unfold preOutOf
  by_cases htip : 412 ≤ j
  · rw [if_pos htip, if_pos htip, (hs j hj2 hj824).1]
  · rw [if_neg htip, if_neg htip]
    have sj := hs j hj2 hj824
    have sl := hs (2 * j) (by omega) (by omega)
    have sr := hs (2 * j + 1) (by omega) (by omega)
    dsimp only
    rw [sj.1, sj.2.1, sl.1, sl.2.2, sr.1, sr.2.2]

theorem rootPick_congr {H C : Heap} (hs : ∀ k, 2 ≤ k → k < 824 → SameData (H k) (C k)) :
    rootPick H = rootPick C := by
  have pick_eq : ∀ (f j i : Nat), 2 ≤ j → j < 824 → pickH H f j i = pickH C f j i := by
    intro f
    induction f with
    | zero =>
      intro j i hj2 hj824
      simp only [pickH, (hs j hj2 hj824).1]
    | succ f ih =>
      intro j i hj2 hj824
      unfold pickH
      by_cases htip : 412 ≤ j
      · rw [if_pos htip, if_pos htip, (hs j hj2 hj824).1]
      · rw [if_neg htip, if_neg htip]
        dsimp only
        rw [(hs j hj2 hj824).1, ih (2 * j) _ (by omega) (by omega),
          ih (2 * j + 1) _ (by omega) (by omega)]
  unfold rootPick
  have s2 := hs 2 (by decide) (by decide)
  have s3 := hs 3 (by decide) (by decide)
  rw [s2.1, s2.2.2, s3.1, s3.2.2]
  cases hp : (pairsB 1 (C 2).es (C 3).es (C 2).use (C 3).use).head? with
  | none => rfl
  | some p =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    exact ⟨pick_eq 9 2 p.1 (by decide) (by decide), pick_eq 9 3 p.2 (by decide) (by decide)⟩

theorem passAt_retry_streamWf (h : Hash) (T : List (Node × Node × Node)) (S1 S2 : Shape)
    {x : Half} (he : evalWithAnswerFn h (passAt T S1 S2) = .retry x) :
    St.StreamWf h T S1 x.l ∧ St.StreamWf h T S2 x.r := by
  have g := (fillP_stream h T 1 S1 S2
    (nextP T S1) (nextP T S2) (nextP_stream h T _) (nextP_stream h T _)
    (S1.cap + S2.cap) [] ⟨St.init S1, St.init S2, 0, []⟩
    ⟨init_streamWf h T _, init_streamWf h T _, by simp [init_es], by simp [init_es], rfl, rfl⟩).1
  unfold passAt at he
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at he
  generalize evalWithAnswerFn h (fillP 1 (nextP T S1) (nextP T S2)
    (S1.cap + S2.cap)
    ⟨St.init S1, St.init S2, 0, []⟩) = y at g he
  have hx : y.2 = x := by
    unfold decideAt at he
    split at he
    · split at he
      · cases he; rfl
      · cases he
    · cases he; rfl
  subst hx
  exact ⟨g.1, g.2.1⟩

theorem recover_confluence (h : Hash) (T : List (Node × Node × Node)) {x : Half}
    (he : evalWithAnswerFn h (firstPass T) = .retry x) :
    let H := evalWithAnswerFn h (batchDown T 822
      (flatten rootShapes.2 x.r (flatten rootShapes.1 x.l fun _ => emptyNode)))
    (∀ k, 2 ≤ k → k < 824 → SameData (H k) (cleanHeap h T k) ∧
      preOutOf h H k = preOutOf h (cleanHeap h T) k) ∧
    evalWithAnswerFn h (recover T x) = rootPick (cleanHeap h T) := by
  obtain ⟨gl, gr⟩ := passAt_retry_streamWf h T rootShapes.1 rootShapes.2 (firstPass_eq T ▸ he)
  have hw := flatten_root_streamNodeWf h T gl gr
  have same := batchDown_confluence h T _ hw 822 _ (fun _ => emptyNode) le_rfl
    (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ hge hlt => absurd hlt (by omega))
  refine ⟨fun k hk2 hk824 => ⟨same k hk2 hk824, preOutOf_congr h same hk2 hk824⟩, ?_⟩
  unfold recover
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  exact rootPick_congr same

/-! ### Clean-heap `DoneAt`, `Nodup` of index pairs, length bound, and prefix-independence -/

theorem cleanHeap_done (h : Hash) (T : List (Node × Node × Node)) :
    ∀ k, 2 ≤ k → k < 824 → DoneAt h T (cleanHeap h T) k :=
  batchDown_done (fun _ => emptyNode) (fun k _ _ => empty_initNodeWf _ k rfl rfl)

theorem useB_pairs_nodup (h : Hash) (j : Nat) (le re F : List Ent) :
    ∀ (ps : List (Nat × Nat)) (es : List Ent) (out : List Nat),
      ps.Nodup →
      (es.map pairOfEnt).Nodup →
      (∀ p ∈ ps, p ∈ es.map pairOfEnt ↔ p ∈ F.map pairOfEnt) →
      (((evalWithAnswerFn h (useB j le re F ps es out)).1).map pairOfEnt).Nodup
  | [], es, _, _, hnd, _ => hnd
  | p :: ps, es, out, hps, hnd, hiff => by
    obtain ⟨hp_notin, hps_nd⟩ := List.nodup_cons.mp hps
    unfold useB
    cases hf : F.findIdx? (fun e => e.li == p.1 && e.ri == p.2) with
    | some i =>
      exact useB_pairs_nodup h j le re F ps es (out ++ [i]) hps_nd hnd
        (fun p' mp => hiff p' (List.mem_cons_of_mem _ mp))
    | none =>
      simp only [evalWithAnswerFn_bind]
      have not_in_F : p ∉ F.map pairOfEnt := by
        intro hm
        obtain ⟨e, he, hp_eq⟩ := List.mem_map.mp hm
        have hfalse := (List.findIdx?_eq_none_iff.mp hf) e he
        simp only [pairOfEnt] at hp_eq
        rw [← hp_eq] at hfalse
        simp at hfalse
      have not_in_es : p ∉ es.map pairOfEnt :=
        fun m => not_in_F ((hiff p (List.mem_cons_self ..)).mp m)
      set e := evalWithAnswerFn h (askB j le re p)
      have he_pair : pairOfEnt e = p := pairOfEnt_askB h j le re p
      have hnd' : ((es ++ [e]).map pairOfEnt).Nodup := by
        rw [List.map_append, List.map_singleton, he_pair, List.nodup_append]
        exact ⟨hnd, List.nodup_singleton p, fun x hx y hy exy => by
          have hyp : y = p := List.mem_singleton.mp hy
          rw [exy, hyp] at hx
          exact not_in_es hx⟩
      refine useB_pairs_nodup h j le re F ps (es ++ [e]) (out ++ [es.length]) hps_nd hnd' ?_
      intro p' mp
      have hne : p' ≠ p := fun eq => hp_notin (eq ▸ mp)
      rw [List.map_append, List.map_singleton, he_pair, List.mem_append, List.mem_singleton]
      exact ⟨fun h1 => (hiff p' (List.mem_cons_of_mem _ mp)).mp (h1.resolve_right hne),
        fun h2 => Or.inl ((hiff p' (List.mem_cons_of_mem _ mp)).mpr h2)⟩

theorem useB_length_le (h : Hash) (j : Nat) (le re F : List Ent) :
    ∀ (ps : List (Nat × Nat)) (es : List Ent) (out : List Nat),
      ((evalWithAnswerFn h (useB j le re F ps es out)).1).length ≤ es.length + ps.length
  | [], es, _ => by simp [useB]
  | p :: ps, es, out => by
    unfold useB
    cases F.findIdx? (fun e => e.li == p.1 && e.ri == p.2) with
    | some i =>
      have ih := useB_length_le h j le re F ps es (out ++ [i])
      simp only [List.length_cons]; omega
    | none =>
      simp only [evalWithAnswerFn_bind, List.length_cons]
      have ih := useB_length_le h j le re F ps
        (es ++ [evalWithAnswerFn h (askB j le re p)]) (out ++ [es.length])
      rw [List.length_append, List.length_singleton] at ih
      omega

theorem cleanHeap_join_step (h : Hash) (T : List (Node × Node × Node)) {j : Nat}
    (hj2 : 2 ≤ j) (hj412 : j < 412) :
    let H := cleanHeap h T
    let L := H (2 * j)
    let R := H (2 * j + 1)
    let X := L.es.take L.done
    let Y := R.es.take R.done
    let F := ((allStream j X Y (X.length + Y.length)).take (capAt j)).map (mkEnt h j L.es R.es)
    let ps := (pairsB j L.es R.es L.use R.use).take (capAt j)
    let r := evalWithAnswerFn h (useB j L.es R.es F ps F [])
    H j = ⟨r.1, 0, [], F.length, loneB r.1 r.2⟩ := by
  have step_at : ∀ (n : Nat) (C : Heap), n ≤ 822 →
      (∀ k, 2 ≤ k → k < n + 2 → C k = emptyNode) →
      2 ≤ j → j < n + 2 →
      let H := evalWithAnswerFn h (batchDown T n C)
      let L := H (2 * j)
      let R := H (2 * j + 1)
      let X := L.es.take L.done
      let Y := R.es.take R.done
      let F := ((allStream j X Y (X.length + Y.length)).take (capAt j)).map (mkEnt h j L.es R.es)
      let ps := (pairsB j L.es R.es L.use R.use).take (capAt j)
      let r := evalWithAnswerFn h (useB j L.es R.es F ps F [])
      H j = ⟨r.1, 0, [], F.length, loneB r.1 r.2⟩ := by
    intro n
    induction n with
    | zero => intro C _ _ hj2' hlt; omega
    | succ n ih =>
      intro C hn hpend hj2' hlt
      simp only [batchDown, evalWithAnswerFn_bind]
      let C1 := evalWithAnswerFn h (batchNode T (n + 2) C)
      by_cases heq : j = n + 2
      · rw [← heq]
        have preserve_above : ∀ (m : Nat) (D : Heap), m < j - 1 →
            ∀ k, j ≤ k → evalWithAnswerFn h (batchDown T m D) k = D k := by
          intro m
          induction m with
          | zero => intros; rfl
          | succ m ihm =>
            intro D hm k hk
            simp only [batchDown, evalWithAnswerFn_bind]
            rw [ihm _ (by omega) k hk, batchNode_other h T (m + 2) D k (by omega)]
        let C1j := evalWithAnswerFn h (batchNode T j C)
        have eq_j := preserve_above n C1j (by omega) j le_rfl
        have eq_2j : evalWithAnswerFn h (batchDown T n C1j) (2 * j) = C (2 * j) := by
          rw [preserve_above n C1j (by omega) (2 * j) (by omega)]
          dsimp only [C1j]
          exact batchNode_other h T j C (2 * j) (by omega)
        have eq_2j1 : evalWithAnswerFn h (batchDown T n C1j) (2 * j + 1) = C (2 * j + 1) := by
          rw [preserve_above n C1j (by omega) (2 * j + 1) (by omega)]
          dsimp only [C1j]
          exact batchNode_other h T j C (2 * j + 1) (by omega)
        change (let H := evalWithAnswerFn h (batchDown T n C1j);
          let L := H (2 * j); let R := H (2 * j + 1);
          let X := L.es.take L.done; let Y := R.es.take R.done;
          let F := ((allStream j X Y (X.length + Y.length)).take (capAt j)).map (mkEnt h j L.es R.es);
          let ps := (pairsB j L.es R.es L.use R.use).take (capAt j);
          let r := evalWithAnswerFn h (useB j L.es R.es F ps F []);
          H j = ⟨r.1, 0, [], F.length, loneB r.1 r.2⟩)
        dsimp only
        rw [eq_j, eq_2j, eq_2j1]
        dsimp only [C1j]
        unfold batchNode
        rw [if_neg (by omega : ¬ 412 ≤ j)]
        simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, hpend j hj2' (by omega),
          setH, ↓reduceIte]
        have hx_le : ((C (2 * j)).es.take (C (2 * j)).done).length ≤ (C (2 * j)).done :=
          List.length_take_le _ _
        have hy_le : ((C (2 * j + 1)).es.take (C (2 * j + 1)).done).length ≤
            (C (2 * j + 1)).done := List.length_take_le _ _
        have fC := moreB_closed_form h j (capAt j) (C (2 * j)).es (C (2 * j + 1)).es
          ((C (2 * j)).es.take (C (2 * j)).done) ((C (2 * j + 1)).es.take (C (2 * j + 1)).done)
          (capAt j + (C (2 * j)).done + (C (2 * j + 1)).done) [] 0 [] []
          (Nat.zero_le _) (Nat.zero_le _) (by omega) rfl rfl
        rw [show emptyNode.es = [] from rfl, show emptyNode.s = 0 from rfl,
          show emptyNode.q = [] from rfl, fC]
      · refine ih C1 (by omega) ?_ hj2' (by omega)
        intro k hk2 hklt
        dsimp only [C1]
        rw [batchNode_other h T (n + 2) C k (by omega)]
        exact hpend k hk2 (by omega)
  exact step_at 822 (fun _ => emptyNode) le_rfl (fun _ _ _ => rfl) hj2 (by omega)

theorem cleanHeap_pairs_nodup_of (h : Hash) (T : List (Node × Node × Node)) (H : Heap) {j : Nat}
    (eq :
      let L := H (2 * j)
      let R := H (2 * j + 1)
      let X := L.es.take L.done
      let Y := R.es.take R.done
      let F := ((allStream j X Y (X.length + Y.length)).take (capAt j)).map (mkEnt h j L.es R.es)
      let ps := (pairsB j L.es R.es L.use R.use).take (capAt j)
      let r := evalWithAnswerFn h (useB j L.es R.es F ps F [])
      H j = ⟨r.1, 0, [], F.length, loneB r.1 r.2⟩)
    (dl : DoneAt h T H (2 * j)) (dr : DoneAt h T H (2 * j + 1)) :
    (((H j).es).map pairOfEnt).Nodup := by
  have l_nd : (H (2 * j)).use.Nodup := by
    unfold DoneAt at dl; split at dl
    · exact dl.2.2.2.2.2
    · exact dl.2.2.2
  have r_nd : (H (2 * j + 1)).use.Nodup := by
    unfold DoneAt at dr; split at dr
    · exact dr.2.2.2.2.2
    · exact dr.2.2.2
  let X := (H (2 * j)).es.take (H (2 * j)).done
  let Y := (H (2 * j + 1)).es.take (H (2 * j + 1)).done
  let F := ((allStream j X Y (X.length + Y.length)).take (capAt j)).map
    (mkEnt h j (H (2 * j)).es (H (2 * j + 1)).es)
  let ps := (pairsB j (H (2 * j)).es (H (2 * j + 1)).es (H (2 * j)).use (H (2 * j + 1)).use).take (capAt j)
  have ps_nd : ps.Nodup := (pairsB_nodup j _ _ l_nd r_nd).sublist (List.take_sublist _ _)
  have F_map : F.map pairOfEnt = (allStream j X Y (X.length + Y.length)).take (capAt j) := by
    simp [F, List.map_map, Function.comp_def, pairOfEnt_mkEnt]
  have F_nd : (F.map pairOfEnt).Nodup := by
    rw [F_map]
    exact (allStream_nodup j X Y _).sublist (List.take_sublist _ _)
  rw [eq]
  exact useB_pairs_nodup h j (H (2 * j)).es (H (2 * j + 1)).es F ps F [] ps_nd F_nd (fun _ _ => Iff.rfl)

theorem cleanHeap_pairs_nodup (h : Hash) (T : List (Node × Node × Node)) {j : Nat}
    (hj2 : 2 ≤ j) (hj412 : j < 412) :
    (((cleanHeap h T j).es).map pairOfEnt).Nodup :=
  cleanHeap_pairs_nodup_of h T (cleanHeap h T) (cleanHeap_join_step h T hj2 hj412)
    (cleanHeap_done h T (2 * j) (by omega) (by omega))
    (cleanHeap_done h T (2 * j + 1) (by omega) (by omega))

theorem cleanHeap_es_le_bnd_of (h : Hash) (T : List (Node × Node × Node)) (H : Heap) {j : Nat}
    (hd : ∀ k, 2 ≤ k → k < 824 → DoneAt h T H k)
    (hstep : j < 412 →
      let L := H (2 * j)
      let R := H (2 * j + 1)
      let X := L.es.take L.done
      let Y := R.es.take R.done
      let F := ((allStream j X Y (X.length + Y.length)).take (capAt j)).map (mkEnt h j L.es R.es)
      let ps := (pairsB j L.es R.es L.use R.use).take (capAt j)
      let r := evalWithAnswerFn h (useB j L.es R.es F ps F [])
      H j = ⟨r.1, 0, [], F.length, loneB r.1 r.2⟩)
    (hj2 : 2 ≤ j) (hj824 : j < 824) :
    ((H j).es).length ≤ bnd j := by
  by_cases htip : 412 ≤ j
  · have dj := hd j hj2 hj824
    unfold DoneAt at dj
    rw [if_pos htip] at dj
    unfold bnd
    rw [if_pos htip, dj.1]
  · have hj412 : j < 412 := by omega
    have eq := hstep hj412
    let X := (H (2 * j)).es.take (H (2 * j)).done
    let Y := (H (2 * j + 1)).es.take (H (2 * j + 1)).done
    let F := ((allStream j X Y (X.length + Y.length)).take (capAt j)).map
      (mkEnt h j (H (2 * j)).es (H (2 * j + 1)).es)
    let ps := (pairsB j (H (2 * j)).es (H (2 * j + 1)).es (H (2 * j)).use (H (2 * j + 1)).use).take (capAt j)
    have hF : F.length ≤ capAt j := by
      simp only [F, List.length_map]
      exact List.length_take_le _ _
    have hps : ps.length ≤ capAt j := List.length_take_le _ _
    have hu := useB_length_le h j (H (2 * j)).es (H (2 * j + 1)).es F ps F []
    unfold bnd
    rw [if_neg htip]
    have hes_eq : (H j).es = (evalWithAnswerFn h (useB j (H (2 * j)).es (H (2 * j + 1)).es F ps F [])).1 := by
      rw [eq]
    rw [hes_eq]
    omega

theorem cleanHeap_es_le_bnd (h : Hash) (T : List (Node × Node × Node)) {j : Nat}
    (hj2 : 2 ≤ j) (hj824 : j < 824) :
    ((cleanHeap h T j).es).length ≤ bnd j :=
  cleanHeap_es_le_bnd_of h T (cleanHeap h T) (cleanHeap_done h T)
    (fun hj412 => cleanHeap_join_step h T hj2 hj412) hj2 hj824

/-! ### Prefix-independence of `cleanHeap`, `nodeQueries`, and `preOutOf` -/

theorem tipsB_congr_hash {h₁ h₂ : Hash} (T : List (Node × Node × Node)) {j : Nat}
    (hj1 : 412 ≤ j) (hj2 : j < 824)
    (hag : ∀ q, scanNode q = some j → h₁ q = h₂ q) :
    ∀ (m : Nat) (es : List Ent),
      evalWithAnswerFn h₁ (tipsB T j m es) = evalWithAnswerFn h₂ (tipsB T j m es)
  | 0, _ => rfl
  | m + 1, es => by
    simp only [tipsB, tipP, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have hq : evalWithAnswerFn h₁ (Alias29.Contest.hQuery (tipQuery j es.length (T.getD (leafOf j) default))) =
        evalWithAnswerFn h₂ (Alias29.Contest.hQuery (tipQuery j es.length (T.getD (leafOf j) default))) :=
      hag _ (scanNode_tipQuery hj1 hj2 _ _)
    rw [hq]
    exact tipsB_congr_hash T hj1 hj2 hag m _

theorem useB_congr_hash {h₁ h₂ : Hash} (j : Nat) (hj1 : 1 ≤ j) (hj2 : j < 412)
    (le re F : List Ent)
    (hag : ∀ q, scanNode q = some j → h₁ q = h₂ q) :
    ∀ (ps : List (Nat × Nat)) (es : List Ent) (out : List Nat),
      evalWithAnswerFn h₁ (useB j le re F ps es out) =
        evalWithAnswerFn h₂ (useB j le re F ps es out)
  | [], _, _ => rfl
  | p :: ps, es, out => by
    unfold useB
    split
    · exact useB_congr_hash j hj1 hj2 le re F hag ps es _
    · simp only [askB, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      have hq : evalWithAnswerFn h₁ (Alias29.Contest.hQuery (joinQuery j (atE le p.1) (atE re p.2))) =
          evalWithAnswerFn h₂ (Alias29.Contest.hQuery (joinQuery j (atE le p.1) (atE re p.2))) :=
        hag _ (scanNode_joinQuery hj1 hj2 _ _)
      rw [hq]
      exact useB_congr_hash j hj1 hj2 le re F hag ps _ _

theorem moreB_congr_hash {h₁ h₂ : Hash} (j n : Nat) (hj1 : 1 ≤ j) (hj2 : j < 412)
    (le re X Y : List Ent)
    (hag : ∀ q, scanNode q = some j → h₁ q = h₂ q) :
    ∀ (fuel : Nat) (es : List Ent) (s : Nat) (q : List (Nat × Nat)),
      evalWithAnswerFn h₁ (moreB j n le re X Y fuel es s q) =
        evalWithAnswerFn h₂ (moreB j n le re X Y fuel es s q)
  | 0, _, _, _ => rfl
  | fuel + 1, es, s, q => by
    unfold moreB
    split
    · rfl
    · split
      · rename_i p q'
        simp only [askB, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        have hq : evalWithAnswerFn h₁ (Alias29.Contest.hQuery (joinQuery j (atE le p.1) (atE re p.2))) =
            evalWithAnswerFn h₂ (Alias29.Contest.hQuery (joinQuery j (atE le p.1) (atE re p.2))) :=
          hag _ (scanNode_joinQuery hj1 hj2 _ _)
        rw [hq]
        exact moreB_congr_hash j n hj1 hj2 le re X Y hag fuel _ s q'
      · split
        · exact moreB_congr_hash j n hj1 hj2 le re X Y hag fuel es (s + 1) _
        · rfl

theorem batchDown_congr_above {h₁ h₂ : Hash} (T : List (Node × Node × Node)) {m : Nat}
    (hm2 : 2 ≤ m)
    (hag : ∀ q, (∃ d, m ≤ d ∧ d < 824 ∧ scanNode q = some d) → h₁ q = h₂ q) :
    ∀ (n : Nat) (H₁ H₂ : Heap), n ≤ 822 →
      (∀ k, m ≤ k → k < 824 → H₁ k = H₂ k) →
      ∀ k, m ≤ k → k < 824 →
        evalWithAnswerFn h₁ (batchDown T n H₁) k = evalWithAnswerFn h₂ (batchDown T n H₂) k
  | 0, H₁, H₂, _, hH => fun k hmk hk824 => hH k hmk hk824
  | n + 1, H₁, H₂, hn, hH => by
    simp only [batchDown, evalWithAnswerFn_bind]
    refine batchDown_congr_above T hm2 hag n _ _ (by omega) ?_
    intro k hmk hk824
    by_cases heq : k = n + 2
    · subst heq
      have hag_k : ∀ q, scanNode q = some (n + 2) → h₁ q = h₂ q :=
        fun q hq => hag q ⟨n + 2, hmk, hk824, hq⟩
      unfold batchNode
      by_cases htip : 412 ≤ n + 2
      · rw [if_pos htip, if_pos htip]
        simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, hH (n + 2) hmk hk824]
        rw [tipsB_congr_hash T htip hk824 hag_k]
        simp [setH]
      · have hlt : n + 2 < 412 := by omega
        rw [if_neg htip, if_neg htip]
        simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure,
          hH (n + 2) hmk hk824,
          hH (2 * (n + 2)) (by omega) (by omega),
          hH (2 * (n + 2) + 1) (by omega) (by omega)]
        rw [moreB_congr_hash (n + 2) _ (by omega) hlt _ _ _ _ hag_k]
        rw [useB_congr_hash (n + 2) (by omega) hlt _ _ _ hag_k]
        simp [setH]
    · rw [batchNode_other h₁ T (n + 2) H₁ k heq, batchNode_other h₂ T (n + 2) H₂ k heq]
      exact hH k hmk hk824

theorem cleanHeap_node_congr {h₁ h₂ : Hash} (T : List (Node × Node × Node)) {m : Nat}
    (hm2 : 2 ≤ m)
    (hag : ∀ q, (∃ d, m ≤ d ∧ d < 824 ∧ scanNode q = some d) → h₁ q = h₂ q) :
    ∀ k, m ≤ k → k < 824 → cleanHeap h₁ T k = cleanHeap h₂ T k :=
  batchDown_congr_above T hm2 hag 822 (fun _ => emptyNode) (fun _ => emptyNode) le_rfl
    (fun _ _ _ => rfl)

attribute [irreducible] cleanHeap

theorem useB_pairs_out_indep (h₁ h₂ : Hash) (j : Nat) (le re F₁ F₂ : List Ent)
    (hF : F₁.map pairOfEnt = F₂.map pairOfEnt) :
    ∀ (ps : List (Nat × Nat)) (es₁ es₂ : List Ent) (out : List Nat),
      es₁.map pairOfEnt = es₂.map pairOfEnt →
      let r₁ := evalWithAnswerFn h₁ (useB j le re F₁ ps es₁ out)
      let r₂ := evalWithAnswerFn h₂ (useB j le re F₂ ps es₂ out)
      r₁.1.map pairOfEnt = r₂.1.map pairOfEnt ∧ r₁.2 = r₂.2
  | [], _, _, _, hes => ⟨hes, rfl⟩
  | p :: ps, es₁, es₂, out, hes => by
    have find_eq : F₁.findIdx? (fun e => e.li == p.1 && e.ri == p.2) =
        F₂.findIdx? (fun e => e.li == p.1 && e.ri == p.2) := by
      have eq1 : F₁.findIdx? (fun e => e.li == p.1 && e.ri == p.2) =
          (F₁.map pairOfEnt).findIdx? (fun q => q.1 == p.1 && q.2 == p.2) := by
        rw [List.findIdx?_map]; rfl
      have eq2 : F₂.findIdx? (fun e => e.li == p.1 && e.ri == p.2) =
          (F₂.map pairOfEnt).findIdx? (fun q => q.1 == p.1 && q.2 == p.2) := by
        rw [List.findIdx?_map]; rfl
      rw [eq1, eq2, hF]
    unfold useB
    rw [find_eq]
    cases F₂.findIdx? (fun e => e.li == p.1 && e.ri == p.2) with
    | some i => exact useB_pairs_out_indep h₁ h₂ j le re F₁ F₂ hF ps es₁ es₂ (out ++ [i]) hes
    | none =>
      simp only [evalWithAnswerFn_bind]
      have hlen : es₁.length = es₂.length := by
        have := congrArg List.length hes
        simpa using this
      rw [hlen]
      refine useB_pairs_out_indep h₁ h₂ j le re F₁ F₂ hF ps _ _ (out ++ [es₂.length]) ?_
      rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton,
        pairOfEnt_askB, pairOfEnt_askB, hes]

theorem queries_preOut_congr_of {h₁ h₂ : Hash} (T : List (Node × Node × Node))
    (H₁ H₂ : Heap) {c : Nat}
    (hd₁ : DoneAt h₁ T H₁ c) (hd₂ : DoneAt h₂ T H₂ c)
    (heqL : c < 412 → H₁ (2 * c) = H₂ (2 * c))
    (heqR : c < 412 → H₁ (2 * c + 1) = H₂ (2 * c + 1))
    (hs₁ : c < 412 →
      let L := H₁ (2 * c); let R := H₁ (2 * c + 1)
      let X := L.es.take L.done; let Y := R.es.take R.done
      let F := ((allStream c X Y (X.length + Y.length)).take (capAt c)).map (mkEnt h₁ c L.es R.es)
      let ps := (pairsB c L.es R.es L.use R.use).take (capAt c)
      let r := evalWithAnswerFn h₁ (useB c L.es R.es F ps F [])
      H₁ c = ⟨r.1, 0, [], F.length, loneB r.1 r.2⟩)
    (hs₂ : c < 412 →
      let L := H₂ (2 * c); let R := H₂ (2 * c + 1)
      let X := L.es.take L.done; let Y := R.es.take R.done
      let F := ((allStream c X Y (X.length + Y.length)).take (capAt c)).map (mkEnt h₂ c L.es R.es)
      let ps := (pairsB c L.es R.es L.use R.use).take (capAt c)
      let r := evalWithAnswerFn h₂ (useB c L.es R.es F ps F [])
      H₂ c = ⟨r.1, 0, [], F.length, loneB r.1 r.2⟩) :
    nodeQueries T H₁ c = nodeQueries T H₂ c ∧ preOutOf h₁ H₁ c = preOutOf h₂ H₂ c := by
  by_cases htip : 412 ≤ c
  · unfold DoneAt at hd₁ hd₂
    rw [if_pos htip] at hd₁ hd₂
    unfold nodeQueries preOutOf
    rw [if_pos htip, if_pos htip, if_pos htip, if_pos htip, hd₁.1, hd₂.1]
    exact ⟨rfl, rfl⟩
  · have hc412 : c < 412 := by omega
    have eqL := heqL hc412
    have eqR := heqR hc412
    have s1 := hs₁ hc412
    have s2 := hs₂ hc412
    dsimp only at s1 s2
    rw [eqL, eqR] at s1
    let L := H₂ (2 * c)
    let R := H₂ (2 * c + 1)
    let X := L.es.take L.done
    let Y := R.es.take R.done
    let F₁ := ((allStream c X Y (X.length + Y.length)).take (capAt c)).map (mkEnt h₁ c L.es R.es)
    let F₂ := ((allStream c X Y (X.length + Y.length)).take (capAt c)).map (mkEnt h₂ c L.es R.es)
    let ps := (pairsB c L.es R.es L.use R.use).take (capAt c)
    have hF_map : F₁.map pairOfEnt = F₂.map pairOfEnt := by
      simp [F₁, F₂, List.map_map, Function.comp_def, pairOfEnt_mkEnt]
    obtain ⟨hpair_eq, hout_eq⟩ := useB_pairs_out_indep h₁ h₂ c L.es R.es F₁ F₂ hF_map ps F₁ F₂ [] hF_map
    refine ⟨?_, ?_⟩
    · unfold nodeQueries
      rw [if_neg htip, if_neg htip, eqL, eqR, s1, s2]
      dsimp only
      have rew : ∀ es : List Ent,
          (es.map fun e => joinQuery c (atE L.es e.li) (atE R.es e.ri)) =
            (es.map pairOfEnt).map fun p => joinQuery c (atE L.es p.1) (atE R.es p.2) := by
        intro es; rw [List.map_map]; rfl
      rw [rew, rew, hpair_eq]
    · unfold preOutOf
      rw [if_neg htip, if_neg htip]
      dsimp only
      rw [eqL, eqR, s1, s2]
      dsimp only
      have pf1 : F₁ <+: (evalWithAnswerFn h₁ (useB c L.es R.es F₁ ps F₁ [])).1 := by
        have p : ∀ ps' es' out', es' <+: (evalWithAnswerFn h₁ (useB c L.es R.es F₁ ps' es' out')).1 := by
          intro ps'; induction ps' with
          | nil => intros; exact List.prefix_refl _
          | cons _ _ ih =>
            intros; unfold useB; split
            · exact ih _ _
            · simp only [evalWithAnswerFn_bind]; exact (List.prefix_append _ _).trans (ih _ _)
        exact p ps F₁ []
      have pf2 : F₂ <+: (evalWithAnswerFn h₂ (useB c L.es R.es F₂ ps F₂ [])).1 := by
        have p : ∀ ps' es' out', es' <+: (evalWithAnswerFn h₂ (useB c L.es R.es F₂ ps' es' out')).1 := by
          intro ps'; induction ps' with
          | nil => intros; exact List.prefix_refl _
          | cons _ _ ih =>
            intros; unfold useB; split
            · exact ih _ _
            · simp only [evalWithAnswerFn_bind]; exact (List.prefix_append _ _).trans (ih _ _)
        exact p ps F₂ []
      obtain ⟨ext1, hext1⟩ := pf1
      obtain ⟨ext2, hext2⟩ := pf2
      rw [← hext1, List.take_left, ← hext2, List.take_left]
      exact hout_eq

/-- At any join `1 ≤ j < 412` and child `c ∈ {2 * j, 2 * j + 1}`, the query list and pre-filter
`out` of `cleanHeap h T` at `c` depend only on `T` and oracle answers at strict descendants
`4 * j ≤ d < 824` (zero dependence on answers at `2 * j` or `2 * j + 1`). -/
theorem cleanHeap_queries_preOut_congr {h₁ h₂ : Hash} (T : List (Node × Node × Node))
    {j c : Nat} (hj1 : 1 ≤ j) (hj412 : j < 412) (hc : c = 2 * j ∨ c = 2 * j + 1)
    (hag : ∀ q, (∃ d, 4 * j ≤ d ∧ d < 824 ∧ scanNode q = some d) → h₁ q = h₂ q) :
    nodeQueries T (cleanHeap h₁ T) c = nodeQueries T (cleanHeap h₂ T) c ∧
      preOutOf h₁ (cleanHeap h₁ T) c = preOutOf h₂ (cleanHeap h₂ T) c := by
  have hc2 : 2 ≤ c := by omega
  have hc824 : c < 824 := by omega
  exact queries_preOut_congr_of T (cleanHeap h₁ T) (cleanHeap h₂ T)
    (cleanHeap_done h₁ T c hc2 hc824)
    (cleanHeap_done h₂ T c hc2 hc824)
    (fun hc412 => cleanHeap_node_congr T (m := 4 * j) (by omega) hag (2 * c) (by omega) (by omega))
    (fun hc412 => cleanHeap_node_congr T (m := 4 * j) (by omega) hag (2 * c + 1) (by omega) (by omega))
    (fun hc412 => cleanHeap_join_step h₁ T hc2 hc412)
    (fun hc412 => cleanHeap_join_step h₂ T hc2 hc412)

#print axioms moreB_closed_form
#print axioms recover_confluence
#print axioms cleanHeap_done
#print axioms cleanHeap_pairs_nodup
#print axioms cleanHeap_es_le_bnd
#print axioms cleanHeap_node_congr
#print axioms cleanHeap_queries_preOut_congr

end Alias29.U2752.Top
