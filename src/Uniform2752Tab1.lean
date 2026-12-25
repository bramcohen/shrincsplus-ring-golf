import Uniform2752SignerTree
import Alias29SrShared

/-! Statement and proofs; built by the lead before landing.

The table model that tree 1 needs. Main's `Tab` / `TabOK` (`Alias29SrShared`) describe a PERFECT heap:
nodes `Tab.Nd i := 2 ≤ i ∧ i < 2 * tip0`, `TabOK.tip0 : tip0 ≤ 512`, tips at the indices
`[tip0, 2 * tip0)`. `signerTree 1` has 1983 nodes, tips at two depths and heap indices up to 1983, so it
is not of that form. This module adds NEW definitions beside main's (nothing of `Alias29SrShared` changes):

* `nodesFrom t i` / `nodesOf t` (root index `1`, children `2 i`, `2 i + 1`): the list of pairs
  (heap index, room); room `2 * cap` for a join, the width for a tip. `nonRoot` keeps indices `≥ 2`;
  `tableBytes t` is the sum of `24 * room` over the non-root nodes.
* `NodeTable nd room eb lo hi`: the two fields of `TabOK.eb` / `TabOK.sep` that concern the entries, over
  an arbitrary index predicate: every node's interval `[eb i, eb i + 24 * room i)` lies in `[lo, hi)`, and
  the intervals of two distinct nodes are disjoint. `TrTable lo hi t eb` is `NodeTable` applied to the
  non-root nodes of an arbitrary `Tr`.

Proved:
1. `nodeTable_of_tabOK`: for `TabOK T`, `NodeTable T.Nd T.room T.eb 0x190000 srEntHi` (disjointness from
   `TabOK.sep` through `Own`, as in `Uniform2752.Layout.sum_room_le`). The converse needs only that a
   table `T` has `eb`, `room` that agree with the given `eb`, `room` on `T.Nd`, and the other fields of
   `TabOK` (`lb`, `ub`, `bt`, `sep` for the buckets and states, `lu`, ...): `NodeTable` does not mention
   `lb`, `ub`, the node states or the heap.
2. `tableBytes_eq` (the bridge): for ANY `Tr`, `tableBytes t = entryBytes t`
   (`Uniform2752.SignerTree.entryBytes`), by structural induction (`sum_from`: for a root index `≥ 2` the
   sum over `nodesFrom t i` is `subBytes t`).
3. `NodeTable.sum_le` (disjoint intervals inside `[lo, hi)`: `∑ 24 * room ≤ hi - lo`), then
   `TrTable.bytes_le`, `not_trTable_of_gt`, and for the signer trees
   `no_table_zero/one/two : ¬ ∃ eb, TrTable 0x190000 0x58c000 (signerTree i) eb`
   with the excesses `303264 / 623616 / 574848` (`excess_zero/one/two`).
   `nodesFrom_nodup` (indices of a tree are distinct, by a division invariant) links the list sum to a
   `Finset` sum.

NOT claimed: that a `Tab` exists for these trees (it cannot: the entries do not fit), nor anything about
`lb`, `ub`, buckets or states.

Where main's program-side lemmas consume `TabOK.tip0 : tip0 ≤ 512` (as `hT.tip0.2`; first use per lemma,
file:line lemma) and so would have to be re-proved for a 2,752 image (found by
`git grep -n 'tip0' origin/main -- 'src/Alias29*.lean' 'src/Uniform2752*.lean'`):
  Alias29SrBatchAll.lean:59 jr_post; :93 ub_mr; :124 join_stmt
  Alias29SrBatchX.lean:94 UV.hl; :125 xS; :326 use_stmt
  Alias29SrBatchY.lean:56 Own.rangeB; :161 Env.ur; :193 UV.scr; :207 UV.kid; :287 putES
  Alias29SrBatchYl.lean:44 UV.app; :198 yS
  Alias29SrBatchMark.lean:181 full_spec
  Alias29SrCall.lean:49 log2_lt
  Alias29SrChain.lean:135 append_spec; :228 pair_spec; :272 next_spec
  Alias29SrLazyBlk.lean:92 Own.rangeZ; :174 LazyAt.frameZ
  Alias29SrLazyEnd.lean:42 fz_le
  Alias29SrLazyPut.lean:84 putS_spec; :239 next_q; :356 pairS_spec
  Alias29SrLazyTree.lean:173 NodeL.frameW
  Alias29SrMore.lean:103 own_eb; :106 own_lb; :151 ask_step; :280 read_core; :388 skip_step;
    :431 more_loop; :564 more_stmt
  Alias29SrRead.lean:84 read_specB; :307 read_spec
  Alias29SrUse.lean:66 env_frN; :79 post_frN; :298 mask_spec; :333 tail_spec; :510 nonce_loop;
    :572 tip_stmt
  Alias29SrWalk.lean:71 own_wrk
  Alias29SrTopMain.lean:283 hp_sep (also uses `hp + 128 * tip0`)
  Alias29SrTopRun.lean:149 Env.out (`hp + 128 * tip0`)
  Alias29SrTabs.lean:253 msT_ok (builds `TabOK` including `tip0 ≤ 512` and `hp + 128 * tip0`)
  Alias29SrShared.lean:108 TabOK.tip0, :112 TabOK.hp (the fields themselves)
  Alias29SrContext.lean:164 MsSpec3 (statement mentions the bound)
  (the line is the first occurrence in the lemma; later uses in the same lemma are not listed).
Of these, the ones that need only the numeric bound `tip0 ≤ 512` (address-range arithmetic with
`2 * tip0 ≤ 1024`) are the `Own.range*`, `own_*`, `*_stmt`, `*_spec` lemmas; the bound enters through
`2 ^ bt`, `sa j = 0x110000 + 32 * j` and `hp + 128 * tip0 ≤ 0x110000` (node states hold 1024 nodes,
`MS_STATE = 32768`); for tree 1 the indices go to 1983, so `sa` and `hp` need a larger state/heap window.
Perfect-heap SHAPE consumers (tips exactly at `[tip0, 2 * tip0)`, nodes exactly `< 2 * tip0`, `i.log2`
as the depth, iteration up to `2 * tip0`):
  Alias29SrShared.lean:85 Tab.Nd; :149 Fits (tip case `tip0 ≤ i < 2 * tip0`); :136 (Walk) EntN
  Alias29SrTabs.lean:95 msT (`eb i := tE k i.log2 + (i - 2 ^ i.log2) * ...`); :123 nodeRow; :161 msT_bt;
    :253 msT_ok
  Alias29SrContext.lean:157 msLv (`H - Nat.log2 i`)
  Alias29SrAll.lean:57 lg (`(2 ^ d + i).log2 = d`)
  Alias29SrTopTree.lean:326 log2_next; :350 lvlS (`2 ^ ((i - 1).log2 + 1)`); :545 endC; :554 twR;
    :582 twS (iterate to `2 * tip0`)
  Alias29SrTopPick.lean:198 pkR; :353 pkL; :388 pickS1 (the pick pass `i + 1 < 2 * tip0`)
  Alias29SrTopMain.lean:533 topC, :545 fillS, :648 top_spec (`twC T (2 * T.tip0 - 2) 2`,
    `74 * T.tip0`)
  Alias29SrSum.lean:29 twC_eq, :37 msSum; Alias29SrTop.lean:22 (`twC T (2 * T.tip0 - 2) 2 + 74 * T.tip0`)
  Alias29SrLazyHash.lean:260 htip_spec (`tip0 ≤ i < 2 * tip0`); Alias29SrTopRun.lean:135 Pre (`inp`)
  Alias29SrLeaves.lean:64, Alias29RingRoot.lean:60/67 (`tip0 h = 2 ^ h`, `i < 2 * tip0 h`)
  Uniform2752Layout.lean:288 sum_room_le (range `Ico 2 (2 * T.tip0)`; this module's
  `nodeTable_of_tabOK` + `NodeTable.sum_le` give the same fit for any index set)
`Own`, `Scr`, `TabOK.sep` are stated for `j < 2 * T.tip0`, so every frame lemma (`Same.own`,
`SubO.not`, `chg_own`, `keep_own`, ... in Alias29SrLazyTree / SrWalk / SrTopTree) quantifies over the
perfect heap too. -/

set_option autoImplicit false

namespace Uniform2752.Tab1

open Alias29.Images.FieldTree.Sr
open Uniform2752.SignerTree

/-! ### Nodes of an arbitrary tree -/

/-- Heap-indexed nodes of `t` with root index `i`: (index, room). -/
def nodesFrom : Tr → ℕ → List (ℕ × ℕ)
  | .tip r, i => [(i, r)]
  | .join _ n l r, i => (i, 2 * n) :: (nodesFrom l (2 * i) ++ nodesFrom r (2 * i + 1))

/-- The nodes of `t` with root index `1`. -/
def nodesOf (t : Tr) : List (ℕ × ℕ) := nodesFrom t 1

/-- The non-root nodes: index at least `2`. -/
def nonRoot (L : List (ℕ × ℕ)) : List (ℕ × ℕ) := L.filter (fun p => decide (2 ≤ p.1))

/-- Sum of `24 * room` over the non-root nodes. -/
def tableBytes (t : Tr) : ℕ := ((nonRoot (nodesOf t)).map (fun p => 24 * p.2)).sum

/-- Room of the node with index `i` in a list of nodes (`0` if absent). -/
def roomIn : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (j, r) :: L, i => if j = i then r else roomIn L i

/-- The index predicate of the non-root nodes of `t`. -/
def trNd (t : Tr) (i : ℕ) : Prop := 2 ≤ i ∧ ∃ r, (i, r) ∈ nodesOf t

/-! ### The abstract table -/

/-- Entry intervals `[eb i, eb i + 24 * room i)` of the nodes `nd` lie in `[lo, hi)` and are disjoint. -/
structure NodeTable (nd : ℕ → Prop) (room eb : ℕ → ℕ) (lo hi : ℕ) : Prop where
  inside : ∀ i, nd i → lo ≤ eb i ∧ eb i + 24 * room i ≤ hi
  apart : ∀ i j, nd i → nd j → i ≠ j → ∀ a, eb i ≤ a → a < eb i + 24 * room i →
    eb j ≤ a → a < eb j + 24 * room j → False

/-- The table of the non-root nodes of the tree `t`. -/
def TrTable (lo hi : ℕ) (t : Tr) (eb : ℕ → ℕ) : Prop :=
  NodeTable (trNd t) (roomIn (nodesOf t)) eb lo hi

/-! ### (1) Main's perfect heap is an instance -/

theorem nodeTable_of_tabOK (T : Tab) (h : TabOK T) :
    NodeTable T.Nd T.room T.eb 0x190000 0x58c000 := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have h1 := (h.eb i hi).2.2
    exact h1
  · intro i j hi hj hne a ha1 ha2 hb1 hb2
    apply hne
    have h1 : 1 ≤ i := by have := hi.1; omega
    have h3 : 1 ≤ j := by have := hj.1; omega
    exact h.sep i j a h1 hi.2 h3 hj.2 (by unfold Own; exact Or.inr ⟨hi, Or.inl ⟨ha1, ha2⟩⟩)
      (by unfold Own; exact Or.inr ⟨hj, Or.inl ⟨hb1, hb2⟩⟩)

/-! ### (2) The bridge: the sum is `entryBytes` -/

theorem nodesFrom_ge : ∀ (t : Tr) (i : ℕ), ∀ p ∈ nodesFrom t i, i ≤ p.1
  | .tip r, i, p, hp => by
    simp only [nodesFrom, List.mem_singleton] at hp
    subst hp
    exact Nat.le_refl _
  | .join b n l r, i, p, hp => by
    simp only [nodesFrom, List.mem_cons, List.mem_append] at hp
    rcases hp with h | h | h
    · subst h
      exact Nat.le_refl _
    · have := nodesFrom_ge l (2 * i) p h
      omega
    · have := nodesFrom_ge r (2 * i + 1) p h
      omega

theorem sum_from : ∀ (t : Tr) (i : ℕ), 2 ≤ i →
    ((nodesFrom t i).map (fun p => 24 * p.2)).sum = subBytes t
  | .tip r, i, _ => by
    simp [nodesFrom, subBytes]
  | .join b n l r, i, hi => by
    have hl := sum_from l (2 * i) (by omega)
    have hr := sum_from r (2 * i + 1) (by omega)
    simp only [nodesFrom, List.map_cons, List.map_append, List.sum_cons, List.sum_append, subBytes]
    rw [hl, hr]
    omega

theorem nonRoot_cons_lt (p : ℕ × ℕ) (L : List (ℕ × ℕ)) (h : p.1 < 2) :
    nonRoot (p :: L) = nonRoot L := by
  have h' : ¬ (2 ≤ p.1) := by omega
  simp [nonRoot, List.filter_cons, h']

theorem nonRoot_append (A B : List (ℕ × ℕ)) :
    nonRoot (A ++ B) = nonRoot A ++ nonRoot B := by
  simp [nonRoot, List.filter_append]

theorem nonRoot_self (t : Tr) (i : ℕ) (hi : 2 ≤ i) : nonRoot (nodesFrom t i) = nodesFrom t i := by
  unfold nonRoot
  apply List.filter_eq_self.2
  intro p hp
  have := nodesFrom_ge t i p hp
  exact decide_eq_true (by omega)

theorem mem_nonRoot (p : ℕ × ℕ) (L : List (ℕ × ℕ)) : p ∈ nonRoot L ↔ p ∈ L ∧ 2 ≤ p.1 := by
  simp [nonRoot]

theorem tableBytes_eq : ∀ t : Tr, tableBytes t = entryBytes t
  | .tip r => rfl
  | .join b n l r => by
    have h1 : nodesOf (.join b n l r) = (1, 2 * n) :: (nodesFrom l 2 ++ nodesFrom r 3) := rfl
    have hl := nonRoot_self l 2 (Nat.le_refl 2)
    have hr := nonRoot_self r 3 (by omega)
    have h2 : nonRoot (nodesOf (.join b n l r)) = nodesFrom l 2 ++ nodesFrom r 3 := by
      rw [h1, nonRoot_cons_lt _ _ (by show (1 : ℕ) < 2; omega), nonRoot_append, hl, hr]
    unfold tableBytes
    rw [h2, List.map_append, List.sum_append, sum_from l 2 (Nat.le_refl 2),
      sum_from r 3 (by omega)]
    rfl

/-! ### Distinct indices -/

theorem nodesFrom_div : ∀ (t : Tr) (i : ℕ), ∀ p ∈ nodesFrom t i, ∃ k, p.1 / 2 ^ k = i
  | .tip r, i, p, hp => by
    simp only [nodesFrom, List.mem_singleton] at hp
    subst hp
    exact ⟨0, by simp⟩
  | .join b n l r, i, p, hp => by
    simp only [nodesFrom, List.mem_cons, List.mem_append] at hp
    rcases hp with h | h | h
    · subst h
      exact ⟨0, by simp⟩
    · obtain ⟨k, hk⟩ := nodesFrom_div l (2 * i) p h
      refine ⟨k + 1, ?_⟩
      rw [pow_succ, ← Nat.div_div_eq_div_mul, hk]
      omega
    · obtain ⟨k, hk⟩ := nodesFrom_div r (2 * i + 1) p h
      refine ⟨k + 1, ?_⟩
      rw [pow_succ, ← Nat.div_div_eq_div_mul, hk]
      omega

theorem no_overlap (i p k k' : ℕ) (hi : 1 ≤ i) (h1 : p / 2 ^ k = 2 * i)
    (h2 : p / 2 ^ k' = 2 * i + 1) : False := by
  rcases Nat.le_total k k' with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : p / 2 ^ (k + m) = p / 2 ^ k / 2 ^ m := by
      rw [pow_add, Nat.div_div_eq_div_mul]
    rw [e, h1] at h2
    have h3 := Nat.div_le_self (2 * i) (2 ^ m)
    generalize 2 * i / 2 ^ m = q at h2 h3
    omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : p / 2 ^ (k' + m) = p / 2 ^ k' / 2 ^ m := by
      rw [pow_add, Nat.div_div_eq_div_mul]
    rw [e, h2] at h1
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      rw [pow_zero, Nat.div_one] at h1
      omega
    · have h2m : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      have h3 := Nat.div_le_div_left h2m (by norm_num : 0 < 2) (a := 2 * i + 1)
      generalize (2 * i + 1) / 2 ^ m = q at h1 h3
      omega

theorem nodesFrom_nodup : ∀ (t : Tr) (i : ℕ), 1 ≤ i → ((nodesFrom t i).map Prod.fst).Nodup
  | .tip r, i, _ => by
    simp [nodesFrom]
  | .join b n l r, i, hi => by
    have hl := nodesFrom_nodup l (2 * i) (by omega)
    have hr := nodesFrom_nodup r (2 * i + 1) (by omega)
    have hap : ((nodesFrom l (2 * i)).map Prod.fst ++ (nodesFrom r (2 * i + 1)).map Prod.fst).Nodup := by
      refine List.pairwise_append.2 ⟨hl, hr, ?_⟩
      intro a ha c hc hac
      obtain ⟨p, hp, hpa⟩ := List.mem_map.1 ha
      obtain ⟨q, hq, hqc⟩ := List.mem_map.1 hc
      obtain ⟨k, hk⟩ := nodesFrom_div l (2 * i) p hp
      obtain ⟨k', hk'⟩ := nodesFrom_div r (2 * i + 1) q hq
      have e : p.1 = q.1 := by omega
      rw [e] at hk
      exact no_overlap i q.1 k k' hi hk hk'
    have hhead : ∀ a ∈ (nodesFrom l (2 * i)).map Prod.fst ++
        (nodesFrom r (2 * i + 1)).map Prod.fst, i ≠ a := by
      intro a ha
      rcases List.mem_append.1 ha with h | h
      · obtain ⟨p, hp, hpa⟩ := List.mem_map.1 h
        have := nodesFrom_ge l (2 * i) p hp
        omega
      · obtain ⟨p, hp, hpa⟩ := List.mem_map.1 h
        have := nodesFrom_ge r (2 * i + 1) p hp
        omega
    simp only [nodesFrom, List.map_cons, List.map_append]
    exact List.nodup_cons.2 ⟨fun h => hhead i h rfl, hap⟩

theorem roomIn_of_mem : ∀ (L : List (ℕ × ℕ)) (i r : ℕ), (L.map Prod.fst).Nodup →
    (i, r) ∈ L → roomIn L i = r
  | [], i, r, _, h => absurd h (by simp)
  | (j, s) :: L, i, r, hnd, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 h with h | h
    · obtain ⟨e1, e2⟩ := Prod.mk.inj h
      subst e1
      subst e2
      simp [roomIn]
    · have hne : j ≠ i := by
        intro e
        subst e
        exact hnd.1 (List.mem_map.2 ⟨_, h, rfl⟩)
      show (if j = i then s else roomIn L i) = r
      rw [if_neg hne]
      exact roomIn_of_mem L i r hnd.2 h

/-! ### (3) Fit -/

theorem NodeTable.sum_le {nd : ℕ → Prop} {room eb : ℕ → ℕ} {lo hi : ℕ}
    (h : NodeTable nd room eb lo hi) (S : Finset ℕ) (hS : ∀ i ∈ S, nd i) :
    ∑ i ∈ S, 24 * room i ≤ hi - lo := by
  have hA : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      Disjoint (Finset.Ico (eb i) (eb i + 24 * room i)) (Finset.Ico (eb j) (eb j + 24 * room j)) := by
    intro i hi' j hj hne
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_Ico] at ha hb
    exact h.apart i j (hS i hi') (hS j hj) hne a ha.1 ha.2 hb.1 hb.2
  have hP : (↑S : Set ℕ).PairwiseDisjoint (fun i => Finset.Ico (eb i) (eb i + 24 * room i)) :=
    fun i hi' j hj hne => hA i hi' j hj hne
  have hcard : (S.biUnion (fun i => Finset.Ico (eb i) (eb i + 24 * room i))).card =
      ∑ i ∈ S, (Finset.Ico (eb i) (eb i + 24 * room i)).card := by
    first
      | exact Finset.card_biUnion hA
      | exact Finset.card_biUnion hP
  have hsub : S.biUnion (fun i => Finset.Ico (eb i) (eb i + 24 * room i)) ⊆ Finset.Ico lo hi := by
    intro a ha
    rw [Finset.mem_biUnion] at ha
    obtain ⟨i, hi', hai⟩ := ha
    rw [Finset.mem_Ico] at hai ⊢
    have h1 := h.inside i (hS i hi')
    omega
  have hle : (S.biUnion (fun i => Finset.Ico (eb i) (eb i + 24 * room i))).card ≤
      (Finset.Ico lo hi).card := by
    first
      | exact Finset.card_le_card hsub
      | exact Finset.card_le_of_subset hsub
  have hsum : ∑ i ∈ S, (Finset.Ico (eb i) (eb i + 24 * room i)).card = ∑ i ∈ S, 24 * room i := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Nat.card_Ico]
    omega
  rw [hcard, hsum, Nat.card_Ico] at hle
  exact hle

theorem sum_toFinset' (f : ℕ → ℕ) : ∀ (l : List ℕ), l.Nodup → l.toFinset.sum f = (l.map f).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using h.1), List.map_cons, List.sum_cons,
      sum_toFinset' f l h.2]

theorem list_sum_congr (L : List (ℕ × ℕ)) :
    ∀ (M : List (ℕ × ℕ)), (∀ p ∈ M, roomIn L p.1 = p.2) →
      ((M.map Prod.fst).map (fun i => 24 * roomIn L i)).sum = (M.map (fun p => 24 * p.2)).sum
  | [], _ => rfl
  | p :: M, h => by
    simp only [List.map_cons, List.sum_cons]
    rw [h p (by simp), list_sum_congr L M (fun q hq => h q (by simp [hq]))]

theorem nonRoot_sublist (L : List (ℕ × ℕ)) : (nonRoot L).Sublist L := by
  unfold nonRoot
  apply List.filter_sublist

theorem TrTable.bytes_le {lo hi : ℕ} {t : Tr} {eb : ℕ → ℕ} (h : TrTable lo hi t eb) :
    tableBytes t ≤ hi - lo := by
  have hnd : ((nodesOf t).map Prod.fst).Nodup := nodesFrom_nodup t 1 (Nat.le_refl 1)
  have hM : ((nonRoot (nodesOf t)).map Prod.fst).Nodup :=
    List.Nodup.sublist ((nonRoot_sublist (nodesOf t)).map Prod.fst) hnd
  have hS : ∀ i ∈ ((nonRoot (nodesOf t)).map Prod.fst).toFinset, trNd t i := by
    intro i hi'
    obtain ⟨p, hp, hpi⟩ := List.mem_map.1 (List.mem_toFinset.1 hi')
    have hp' := (mem_nonRoot p (nodesOf t)).1 hp
    subst hpi
    exact ⟨hp'.2, p.2, hp'.1⟩
  have fit := NodeTable.sum_le h _ hS
  rw [sum_toFinset' _ _ hM] at fit
  have hr : ∀ p ∈ nonRoot (nodesOf t), roomIn (nodesOf t) p.1 = p.2 := by
    intro p hp
    exact roomIn_of_mem (nodesOf t) p.1 p.2 hnd ((mem_nonRoot p (nodesOf t)).1 hp).1
  rw [list_sum_congr (nodesOf t) _ hr] at fit
  exact fit

theorem not_trTable_of_gt {t : Tr} {lo hi : ℕ} (h : hi - lo < entryBytes t) :
    ¬ ∃ eb, TrTable lo hi t eb := by
  rintro ⟨eb, h'⟩
  have h1 := TrTable.bytes_le h'
  rw [tableBytes_eq] at h1
  omega

/-! ### The three signer trees -/

theorem no_table_zero : ¬ ∃ eb, TrTable 0x190000 0x58c000 (signerTree 0) eb :=
  not_trTable_of_gt (t := signerTree 0) (lo := 0x190000) (hi := 0x58c000)
    (by have h1 := entryBytes_zero.2.1; omega)

theorem no_table_one : ¬ ∃ eb, TrTable 0x190000 0x58c000 (signerTree 1) eb :=
  not_trTable_of_gt (t := signerTree 1) (lo := 0x190000) (hi := 0x58c000)
    (by have h1 := entryBytes_one.2.1; omega)

theorem no_table_two : ¬ ∃ eb, TrTable 0x190000 0x58c000 (signerTree 2) eb :=
  not_trTable_of_gt (t := signerTree 2) (lo := 0x190000) (hi := 0x58c000)
    (by have h1 := entryBytes_two.2.1; omega)

theorem excess_zero : entryBytes (signerTree 0) - (0x58c000 - 0x190000) = 303264 := by
  have h1 := entryBytes_zero.2.2
  omega

theorem excess_one : entryBytes (signerTree 1) - (0x58c000 - 0x190000) = 623616 := by
  have h1 := entryBytes_one.2.2
  omega

theorem excess_two : entryBytes (signerTree 2) - (0x58c000 - 0x190000) = 574848 := by
  have h1 := entryBytes_two.2.2
  omega

#print axioms nodeTable_of_tabOK
#print axioms nodesFrom_ge
#print axioms sum_from
#print axioms nonRoot_cons_lt
#print axioms nonRoot_append
#print axioms nonRoot_self
#print axioms mem_nonRoot
#print axioms tableBytes_eq
#print axioms nodesFrom_div
#print axioms no_overlap
#print axioms nodesFrom_nodup
#print axioms roomIn_of_mem
#print axioms NodeTable.sum_le
#print axioms sum_toFinset'
#print axioms list_sum_congr
#print axioms nonRoot_sublist
#print axioms TrTable.bytes_le
#print axioms not_trTable_of_gt
#print axioms no_table_zero
#print axioms no_table_one
#print axioms no_table_two
#print axioms excess_zero
#print axioms excess_one
#print axioms excess_two

end Uniform2752.Tab1
