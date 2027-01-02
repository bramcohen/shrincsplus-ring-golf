import SignLogCapNondraw2752

/-!
Top-down descendant inversions, exact lazy draw-prefix decompositions, child-exhaustion cases,
and recursive `Nodup` / intermediate no-veto invariants for `TreeModel.evalPhys` and
`RootModel.rootOf` / `RootModel.ovfOf` (`docs/reduction/Uniform2754WorkerThreeLocalRows.md` §2–§4
and `docs/reduction/Uniform2754WorkerThreeLogCap2752.md` §1, §4).

Provided interfaces (in `namespace Uniform2752.GiveUp.LogRows.Orders`):
1. **Prefix / snoc / fresh-element helpers (`take_add_one_eq_snoc`, `nodup_getElem_not_mem_take`,
   `filter_take_length_le`):**
   Every `k < xs.length` in a `Nodup` list satisfies `xs.take (k + 1) = xs.take k ++ [xs[k]]` and
   `xs[k] ∉ xs.take k` (`∀ j < k, xs[j] ≠ xs[k]`), supplying the exact intermediate no-twin /
   no-veto and bucket-uniqueness premise at every tip, unary, nonroot join, and root-child
   insertion.
2. **Combinator `evalPhys = some` inversions & recursive `Nodup` / exact draw prefixes:**
   - `TreeModel.unchanged_evalPhys_length`: any node with `oldCap = newCap` (every unchanged
     subtree node) deterministically produces `xs.Nodup ∧ xs.length = M.newCap`.
   - `TreeModel.singleTip_evalPhys_eq_some`, `TreeModel.singleTip_prefix_eq`,
     `TreeModel.singleTip_fresh_at`.
   - `TreeModel.doubleTip_evalPhys_eq_some`, `TreeModel.doubleTip_prefix_eq`,
     `TreeModel.doubleTip_fresh_at`.
   - `TreeModel.unaryStep_evalPhys_eq_some`, `TreeModel.unaryStep_descendant`,
     `TreeModel.unaryStep_take_eq`, `TreeModel.unaryStep_fresh_at`.
   - `TreeModel.joinNode_evalPhys_eq_some`, `TreeModel.joinNode_descendant`,
     `TreeModel.joinNode_fresh_at`.
3. **Exact half-step & lazy demand child-prefix laws for nonroot `joinNode`s:**
   - `even_lt_stopStep_iff`, `odd_lt_stopStep_iff`, `newp_even_eq`, `newp_odd_eq`,
     `stopStep_cases` (exact child prefix & which child exhausts at `stopStep xs ys`).
   - `joinNode_prefix_at_halfStep`: at any `t ≤ stopStep xs ys`, the emitted prefix depends only
     on `xs.take ((t + 1) / 2)` and `ys.take (t / 2)` and equals
     `zs.take (min (disc agree xs ys t).length newCap)`.
   - `emitHalfStep` & `joinNode_lazy_demand_decomp`: for any lazy parent demand `m ≤ zs.length`,
     gives the exact stopping half-step `t = emitHalfStep agree xs ys m ≤ stopStep xs ys`, exact
     child prefixes `xs.take ((t + 1) / 2)` and `ys.take (t / 2)` consumed, and (when `0 < m`)
     the active suspended half-step decomposition
     `zs.take m = (disc agree xs ys (t - 1)).map f ++ ((newp agree xs ys (t - 1)).take k).map f`.
4. **Root-to-descendant entry (`RootModel.good_descendants`,
   `RootModel.not_ovf_prefix_bucket_le`):**
   Unpacks `(M.rootOf z).Good i` and `¬ M.ovfOf z` into both root-child `evalPhys = some`
   witnesses, `Nodup`, fresh-draw non-membership `L[j] ∉ L.take j` / `R[j] ∉ R.take j`, exact
   stopped root discovery order, and `≤ 256` bucket occupancy on every root-child prefix.
-/

namespace Uniform2752.GiveUp.LogRows.Orders

open Alias29.Shortage (Ans)
open Uniform2752.CapRowBounds (rowMod)
open ShrincsGolfCandidate.Match (disc newp disc_nodup disc_prefix tauH lt_tauH)
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

/-! ### 1. Generic list prefix, snoc, and `Nodup` fresh-element lemmas -/

theorem take_add_one_eq_snoc {α : Type} (xs : List α) {k : ℕ} (hk : k < xs.length) :
    xs.take (k + 1) = xs.take k ++ [xs[k]] := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons a as ih =>
    cases k with
    | zero => rfl
    | succ k =>
      dsimp only [List.take, List.cons_append]
      rw [List.getElem_cons_succ]
      exact congrArg (a :: ·) (ih (Nat.lt_of_succ_lt_succ hk))

theorem nodup_take {α : Type} {xs : List α} (hnd : xs.Nodup) (m : ℕ) :
    (xs.take m).Nodup :=
  hnd.sublist (List.take_sublist m xs)

theorem nodup_getElem_not_mem_take {α : Type} {xs : List α} (hnd : xs.Nodup)
    {k : ℕ} (hk : k < xs.length) :
    xs[k] ∉ xs.take k := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons a as ih =>
    obtain ⟨ha, hnd_as⟩ := List.nodup_cons.mp hnd
    cases k with
    | zero => simp
    | succ k =>
      dsimp only [List.take]
      rw [List.getElem_cons_succ, List.mem_cons, not_or]
      have hk' : k < as.length := Nat.lt_of_succ_lt_succ hk
      exact ⟨fun heq => ha (heq ▸ List.getElem_mem hk'), ih hnd_as hk'⟩

theorem nodup_ne_prior {α : Type} {xs : List α} (hnd : xs.Nodup)
    {j k : ℕ} (hjk : j < k) (hk : k < xs.length) :
    xs[j]'(lt_trans hjk hk) ≠ xs[k] := by
  intro heq
  have hmem : xs[k] ∈ xs.take k := by
    rw [← heq]
    have hlen : (xs.take k).length = k := by simp [Nat.min_eq_left hk.le]
    have hget : (xs.take k)[j]'(by omega) = xs[j]'(lt_trans hjk hk) := by
      simp [List.getElem_take]
    rw [← hget]
    exact List.getElem_mem (by omega)
  exact nodup_getElem_not_mem_take hnd hk hmem

private theorem take_append_le {α : Type} (A B : List α) :
    ∀ {m : ℕ}, m ≤ A.length → (A ++ B).take m = A.take m := by
  induction A with
  | nil =>
    intro m hm
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    rfl
  | cons a as ih =>
    intro m hm
    cases m with
    | zero => rfl
    | succ m =>
      dsimp only [List.cons_append, List.take]
      exact congrArg (a :: ·) (ih (Nat.le_of_succ_le_succ hm))

private theorem take_append_ge {α : Type} (A B : List α) :
    ∀ {m : ℕ}, A.length ≤ m → (A ++ B).take m = A ++ B.take (m - A.length) := by
  induction A with
  | nil =>
    intro m _
    simp
  | cons a as ih =>
    intro m hm
    cases m with
    | zero => simp at hm
    | succ m =>
      dsimp only [List.cons_append, List.take, List.length]
      rw [Nat.succ_sub_succ_eq_sub]
      exact congrArg (a :: ·) (ih (Nat.le_of_succ_le_succ hm))

theorem prefix_take_of_le {α : Type} {xs ys : List α} (hpre : xs <+: ys)
    {m : ℕ} (hm : m ≤ xs.length) :
    ys.take m = xs.take m := by
  rcases hpre with ⟨rest, rfl⟩
  exact take_append_le xs rest hm

theorem filter_take_length_le {α : Type} (p : α → Bool) (xs : List α) (m : ℕ) :
    ((xs.take m).filter p).length ≤ (xs.filter p).length :=
  ((List.take_sublist m xs).filter p).length_le

private theorem map_take_eq {α β : Type} (f : α → β) (xs : List α) :
    ∀ m : ℕ, (xs.map f).take m = (xs.take m).map f := by
  induction xs with
  | nil => intro m; simp
  | cons a as ih =>
    intro m
    cases m with
    | zero => rfl
    | succ m =>
      dsimp only [List.map, List.take]
      exact congrArg (f a :: ·) (ih m)

/-! ### 2. `TreeModel` combinator `evalPhys = some` inversions & recursive `Nodup` / prefixes -/

namespace TreeModel

variable {Q V : Type}

/-- Every unchanged subtree node (`oldCap = newCap`) produces a duplicate-free list of exact
length `newCap` whenever `evalPhys z = some xs`. -/
theorem unchanged_evalPhys_length [DecidableEq Q] (M : TreeModel Q V)
    (heq : M.oldCap = M.newCap) (z : Q → Ans) {xs : List V}
    (he : M.evalPhys z = some xs) :
    xs.Nodup ∧ xs.length = M.newCap := by
  obtain ⟨hnd, hold, hnew⟩ := M.phys_spec z xs he
  exact ⟨hnd, by omega⟩

/-- Exact `evalPhys = some` characterization for `singleTip`. -/
theorem singleTip_evalPhys_eq_some [DecidableEq V]
    (cap : ℕ) (pkt : Fin cap ↪ Q) (dec : Ans → V)
    (hlow : ∀ a b : Ans, dec a = dec b → lowBits 119 a = lowBits 119 b)
    (z : Q → Ans) (zs : List V) :
    (singleTip cap pkt dec hlow).evalPhys z = some zs ↔
      zs = List.ofFn (fun k : Fin cap => dec (z (pkt k))) ∧ zs.Nodup := by
  constructor
  · intro h
    dsimp only [singleTip] at h
    split_ifs at h with hnd
    have heq : zs = List.ofFn (fun k : Fin cap => dec (z (pkt k))) := (Option.some.inj h).symm
    exact ⟨heq, heq ▸ hnd⟩
  · rintro ⟨rfl, hnd⟩
    dsimp only [singleTip]
    rw [if_pos hnd]

theorem singleTip_prefix_eq [DecidableEq V]
    (cap : ℕ) (pkt : Fin cap ↪ Q) (dec : Ans → V)
    (hlow : ∀ a b : Ans, dec a = dec b → lowBits 119 a = lowBits 119 b)
    (z : Q → Ans) {zs : List V}
    (he : (singleTip cap pkt dec hlow).evalPhys z = some zs)
    {m : ℕ} (hm : m ≤ cap) :
    zs.length = cap ∧ zs.Nodup ∧
      zs.take m = (List.finRange m).map
        (fun k => dec (z (pkt ⟨k.val, lt_of_lt_of_le k.isLt hm⟩))) := by
  obtain ⟨rfl, hnd⟩ := (singleTip_evalPhys_eq_some cap pkt dec hlow z zs).mp he
  refine ⟨by simp, hnd, ?_⟩
  refine List.ext_getElem (by simp [Nat.min_eq_left hm]) fun _ _ _ => ?_
  simp

theorem singleTip_fresh_at [DecidableEq V]
    (cap : ℕ) (pkt : Fin cap ↪ Q) (dec : Ans → V)
    (hlow : ∀ a b : Ans, dec a = dec b → lowBits 119 a = lowBits 119 b)
    (z : Q → Ans) {zs : List V}
    (he : (singleTip cap pkt dec hlow).evalPhys z = some zs)
    (k : ℕ) (hk : k < cap) :
    ∃ hlen : k < zs.length,
      zs[k]'hlen = dec (z (pkt ⟨k, hk⟩)) ∧ zs[k]'hlen ∉ zs.take k := by
  obtain ⟨rfl, hnd⟩ := (singleTip_evalPhys_eq_some cap pkt dec hlow z zs).mp he
  refine ⟨by simpa using hk, by simp, nodup_getElem_not_mem_take hnd (by simpa using hk)⟩

/-- Exact `evalPhys = some` characterization for `doubleTip`. -/
theorem doubleTip_evalPhys_eq_some [DecidableEq V]
    (cap : ℕ) (pkt1 : Fin cap ↪ Q) (pkt2 : Fin cap → Ans → Q)
    (h2_inj : ∀ k1 k2 a1 a2, pkt2 k1 a1 = pkt2 k2 a2 → k1 = k2)
    (h12_disj : ∀ k1 k2 a, pkt1 k1 ≠ pkt2 k2 a)
    (dec : Ans → V)
    (hlow : ∀ a b : Ans, dec a = dec b → lowBits 119 a = lowBits 119 b)
    (z : Q → Ans) (zs : List V) :
    (doubleTip cap pkt1 pkt2 h2_inj h12_disj dec hlow).evalPhys z = some zs ↔
      zs = List.ofFn (fun k : Fin cap => dec (z (pkt2 k (z (pkt1 k))))) ∧ zs.Nodup := by
  constructor
  · intro h
    dsimp only [doubleTip] at h
    split_ifs at h with hnd
    have heq : zs = List.ofFn (fun k : Fin cap => dec (z (pkt2 k (z (pkt1 k))))) :=
      (Option.some.inj h).symm
    exact ⟨heq, heq ▸ hnd⟩
  · rintro ⟨rfl, hnd⟩
    dsimp only [doubleTip]
    rw [if_pos hnd]

theorem doubleTip_prefix_eq [DecidableEq V]
    (cap : ℕ) (pkt1 : Fin cap ↪ Q) (pkt2 : Fin cap → Ans → Q)
    (h2_inj : ∀ k1 k2 a1 a2, pkt2 k1 a1 = pkt2 k2 a2 → k1 = k2)
    (h12_disj : ∀ k1 k2 a, pkt1 k1 ≠ pkt2 k2 a)
    (dec : Ans → V)
    (hlow : ∀ a b : Ans, dec a = dec b → lowBits 119 a = lowBits 119 b)
    (z : Q → Ans) {zs : List V}
    (he : (doubleTip cap pkt1 pkt2 h2_inj h12_disj dec hlow).evalPhys z = some zs)
    {m : ℕ} (hm : m ≤ cap) :
    zs.length = cap ∧ zs.Nodup ∧
      zs.take m = (List.finRange m).map
        (fun k =>
          let idx : Fin cap := ⟨k.val, lt_of_lt_of_le k.isLt hm⟩
          dec (z (pkt2 idx (z (pkt1 idx))))) := by
  obtain ⟨rfl, hnd⟩ :=
    (doubleTip_evalPhys_eq_some cap pkt1 pkt2 h2_inj h12_disj dec hlow z zs).mp he
  refine ⟨by simp, hnd, ?_⟩
  refine List.ext_getElem (by simp [Nat.min_eq_left hm]) fun _ _ _ => ?_
  simp

theorem doubleTip_fresh_at [DecidableEq V]
    (cap : ℕ) (pkt1 : Fin cap ↪ Q) (pkt2 : Fin cap → Ans → Q)
    (h2_inj : ∀ k1 k2 a1 a2, pkt2 k1 a1 = pkt2 k2 a2 → k1 = k2)
    (h12_disj : ∀ k1 k2 a, pkt1 k1 ≠ pkt2 k2 a)
    (dec : Ans → V)
    (hlow : ∀ a b : Ans, dec a = dec b → lowBits 119 a = lowBits 119 b)
    (z : Q → Ans) {zs : List V}
    (he : (doubleTip cap pkt1 pkt2 h2_inj h12_disj dec hlow).evalPhys z = some zs)
    (k : ℕ) (hk : k < cap) :
    ∃ hlen : k < zs.length,
      zs[k]'hlen = dec (z (pkt2 ⟨k, hk⟩ (z (pkt1 ⟨k, hk⟩)))) ∧
      zs[k]'hlen ∉ zs.take k := by
  obtain ⟨rfl, hnd⟩ :=
    (doubleTip_evalPhys_eq_some cap pkt1 pkt2 h2_inj h12_disj dec hlow z zs).mp he
  refine ⟨by simpa using hk, by simp, nodup_getElem_not_mem_take hnd (by simpa using hk)⟩

/-- Exact `evalPhys = some` characterization for `unaryStep` (owner quarter/half unary chains). -/
theorem unaryStep_evalPhys_eq_some [DecidableEq V]
    (child : TreeModel Q V) (pkt : V ↪ Q)
    (hdisj : Disjoint child.region (Set.range pkt))
    (dec : Ans → V)
    (hlow : ∀ a b : Ans, dec a = dec b → lowBits 119 a = lowBits 119 b)
    (z : Q → Ans) (ys : List V) :
    (unaryStep child pkt hdisj dec hlow).evalPhys z = some ys ↔
      ∃ xs : List V,
        child.evalPhys z = some xs ∧
        ys = xs.map (fun v => dec (z (pkt v))) ∧
        ys.Nodup := by
  constructor
  · intro h
    dsimp only [unaryStep] at h
    cases hch : child.evalPhys z with
    | none => rw [hch] at h; cases h
    | some xs =>
      rw [hch] at h
      dsimp only at h
      split_ifs at h with hnd
      have heq : ys = xs.map (fun v => dec (z (pkt v))) := (Option.some.inj h).symm
      exact ⟨xs, rfl, heq, heq ▸ hnd⟩
  · rintro ⟨xs, hch, rfl, hnd⟩
    dsimp only [unaryStep]
    rw [hch]
    dsimp only
    rw [if_pos hnd]

theorem unaryStep_take_eq [DecidableEq V]
    (child : TreeModel Q V) (pkt : V ↪ Q)
    (hdisj : Disjoint child.region (Set.range pkt))
    (dec : Ans → V)
    (hlow : ∀ a b : Ans, dec a = dec b → lowBits 119 a = lowBits 119 b)
    (z : Q → Ans) {ys : List V}
    (he : (unaryStep child pkt hdisj dec hlow).evalPhys z = some ys) :
    ∃ xs : List V,
      child.evalPhys z = some xs ∧
      ys = xs.map (fun v => dec (z (pkt v))) ∧
      ys.Nodup ∧ ys.length = xs.length ∧
      ∀ m : ℕ, ys.take m = (xs.take m).map (fun v => dec (z (pkt v))) := by
  obtain ⟨xs, hch, rfl, hnd⟩ :=
    (unaryStep_evalPhys_eq_some child pkt hdisj dec hlow z ys).mp he
  exact ⟨xs, hch, rfl, hnd, List.length_map _, fun m => map_take_eq _ xs m⟩

theorem unaryStep_descendant [DecidableEq Q] [DecidableEq V]
    (child : TreeModel Q V) (pkt : V ↪ Q)
    (hdisj : Disjoint child.region (Set.range pkt))
    (dec : Ans → V)
    (hlow : ∀ a b : Ans, dec a = dec b → lowBits 119 a = lowBits 119 b)
    (z : Q → Ans) {ys : List V}
    (he : (unaryStep child pkt hdisj dec hlow).evalPhys z = some ys) :
    ∃ xs : List V,
      child.evalPhys z = some xs ∧
      xs.Nodup ∧ child.oldCap ≤ xs.length ∧ xs.length ≤ child.newCap ∧
      ys = xs.map (fun v => dec (z (pkt v))) ∧
      ys.Nodup ∧ ys.length = xs.length ∧
      (∀ m : ℕ, ys.take m = (xs.take m).map (fun v => dec (z (pkt v)))) ∧
      ∀ (k : ℕ) (hk : k < xs.length),
        ∃ hk_y : k < ys.length,
          ys[k]'hk_y = dec (z (pkt (xs[k]'hk))) ∧
          ys[k]'hk_y ∉ ys.take k := by
  obtain ⟨xs, hch, hys, hnd_y⟩ :=
    (unaryStep_evalPhys_eq_some child pkt hdisj dec hlow z ys).mp he
  obtain ⟨hnd_x, hold_x, hnew_x⟩ := child.phys_spec z xs hch
  have hlen : ys.length = xs.length := by rw [hys, List.length_map]
  refine ⟨xs, hch, hnd_x, hold_x, hnew_x, hys, hnd_y, hlen,
    fun m => by rw [hys, map_take_eq], ?_⟩
  intro k hk
  have hk_y : k < ys.length := by omega
  have hget : ys[k]'hk_y = dec (z (pkt (xs[k]'hk))) := by
    subst hys; simp
  exact ⟨hk_y, hget, nodup_getElem_not_mem_take hnd_y hk_y⟩

theorem unaryStep_fresh_at [DecidableEq V]
    (child : TreeModel Q V) (pkt : V ↪ Q)
    (hdisj : Disjoint child.region (Set.range pkt))
    (dec : Ans → V)
    (hlow : ∀ a b : Ans, dec a = dec b → lowBits 119 a = lowBits 119 b)
    (z : Q → Ans) {ys : List V}
    (he : (unaryStep child pkt hdisj dec hlow).evalPhys z = some ys)
    (k : ℕ) (hk : k < ys.length) :
    ys[k]'hk ∉ ys.take k := by
  obtain ⟨_, _, _, hnd⟩ := (unaryStep_evalPhys_eq_some child pkt hdisj dec hlow z ys).mp he
  exact nodup_getElem_not_mem_take hnd hk

/-- Exact `evalPhys = some` characterization for `joinNode`. -/
theorem joinNode_evalPhys_eq_some [DecidableEq V]
    (agree : V → V → Bool) (oldCap newCap : ℕ) (hold_new : oldCap ≤ newCap)
    (left right : TreeModel Q V) (hdisjLR : Disjoint left.region right.region)
    (pkt : V × V ↪ Q) (hdisjPkt : Disjoint (left.region ∪ right.region) (Set.range pkt))
    (dec : Ans → V)
    (hlow : ∀ a b : Ans, dec a = dec b → lowBits 119 a = lowBits 119 b)
    (z : Q → Ans) (zs : List V) :
    (joinNode agree oldCap newCap hold_new left right hdisjLR pkt hdisjPkt dec hlow).evalPhys z =
      some zs ↔
      ∃ xs ys : List V,
        left.evalPhys z = some xs ∧
        right.evalPhys z = some ys ∧
        zs = ((disc agree xs ys (stopStep xs ys)).take newCap).map
          (fun pq => dec (z (pkt pq))) ∧
        zs.Nodup ∧
        oldCap ≤ zs.length := by
  constructor
  · intro h
    dsimp only [joinNode] at h
    cases hL : left.evalPhys z with
    | none => rw [hL] at h; cases h
    | some xs =>
      cases hR : right.evalPhys z with
      | none => rw [hL, hR] at h; cases h
      | some ys =>
        rw [hL, hR] at h
        dsimp only at h
        split_ifs at h with hcond
        have heq : zs = ((disc agree xs ys (stopStep xs ys)).take newCap).map
            (fun pq => dec (z (pkt pq))) := (Option.some.inj h).symm
        exact ⟨xs, ys, rfl, rfl, heq, heq ▸ hcond.1, heq ▸ hcond.2⟩
  · rintro ⟨xs, ys, hL, hR, rfl, hnd, hold⟩
    dsimp only [joinNode]
    rw [hL, hR]
    dsimp only
    rw [if_pos ⟨hnd, hold⟩]

/-- Full descendant inversion for `joinNode`: exposes both child lists `xs, ys`, their `Nodup`
and capacity bounds, `ps.Nodup`, `zs.Nodup`, `oldCap ≤ zs.length ≤ newCap`, and intermediate
no-veto (`zs[k] ∉ zs.take k`) at every emitted pair `k < zs.length`. -/
theorem joinNode_descendant [DecidableEq Q] [DecidableEq V]
    (agree : V → V → Bool) (oldCap newCap : ℕ) (hold_new : oldCap ≤ newCap)
    (left right : TreeModel Q V) (hdisjLR : Disjoint left.region right.region)
    (pkt : V × V ↪ Q) (hdisjPkt : Disjoint (left.region ∪ right.region) (Set.range pkt))
    (dec : Ans → V)
    (hlow : ∀ a b : Ans, dec a = dec b → lowBits 119 a = lowBits 119 b)
    (z : Q → Ans) {zs : List V}
    (he : (joinNode agree oldCap newCap hold_new left right hdisjLR pkt hdisjPkt dec hlow).evalPhys
      z = some zs) :
    ∃ xs ys : List V,
      left.evalPhys z = some xs ∧
      right.evalPhys z = some ys ∧
      xs.Nodup ∧ left.oldCap ≤ xs.length ∧ xs.length ≤ left.newCap ∧
      ys.Nodup ∧ right.oldCap ≤ ys.length ∧ ys.length ≤ right.newCap ∧
      let ps := (disc agree xs ys (stopStep xs ys)).take newCap
      ps.Nodup ∧
      zs = ps.map (fun pq => dec (z (pkt pq))) ∧
      zs.Nodup ∧ oldCap ≤ zs.length ∧ zs.length ≤ newCap ∧
      ∀ (k : ℕ) (hk : k < ps.length),
        k < newCap ∧
        dec (z (pkt (ps[k]'hk))) ∉ (ps.take k).map (fun pq => dec (z (pkt pq))) := by
  obtain ⟨xs, ys, hL, hR, hzs, hnd_z, hold_z⟩ :=
    (joinNode_evalPhys_eq_some agree oldCap newCap hold_new left right hdisjLR pkt hdisjPkt
      dec hlow z zs).mp he
  obtain ⟨hnd_x, hold_x, hnew_x⟩ := left.phys_spec z xs hL
  obtain ⟨hnd_y, hold_y, hnew_y⟩ := right.phys_spec z ys hR
  let ps := (disc agree xs ys (stopStep xs ys)).take newCap
  have hps_nd : ps.Nodup :=
    (disc_nodup agree xs ys hnd_x hnd_y _).sublist (List.take_sublist _ _)
  have hps_le : ps.length ≤ newCap := List.length_take_le _ _
  have hzs_le : zs.length ≤ newCap := by rw [hzs, List.length_map]; exact hps_le
  refine ⟨xs, ys, hL, hR, hnd_x, hold_x, hnew_x, hnd_y, hold_y, hnew_y,
    hps_nd, hzs, hnd_z, hold_z, hzs_le, ?_⟩
  intro k hk
  refine ⟨lt_of_lt_of_le hk hps_le, ?_⟩
  have hk_z : k < zs.length := by rw [hzs, List.length_map]; exact hk
  have hnot := nodup_getElem_not_mem_take hnd_z hk_z
  have hget_z : zs[k]'hk_z = dec (z (pkt (ps[k]'hk))) := by
    subst hzs; rw [List.getElem_map]
  have htake_z : zs.take k = (ps.take k).map (fun pq => dec (z (pkt pq))) := by
    rw [hzs, map_take_eq]
  rw [hget_z, htake_z] at hnot
  exact hnot

theorem joinNode_fresh_at [DecidableEq V]
    (agree : V → V → Bool) (oldCap newCap : ℕ) (hold_new : oldCap ≤ newCap)
    (left right : TreeModel Q V) (hdisjLR : Disjoint left.region right.region)
    (pkt : V × V ↪ Q) (hdisjPkt : Disjoint (left.region ∪ right.region) (Set.range pkt))
    (dec : Ans → V)
    (hlow : ∀ a b : Ans, dec a = dec b → lowBits 119 a = lowBits 119 b)
    (z : Q → Ans) {zs : List V}
    (he : (joinNode agree oldCap newCap hold_new left right hdisjLR pkt hdisjPkt dec hlow).evalPhys
      z = some zs)
    (k : ℕ) (hk : k < zs.length) :
    zs[k]'hk ∉ zs.take k := by
  obtain ⟨_, _, _, _, _, hnd, _⟩ :=
    (joinNode_evalPhys_eq_some agree oldCap newCap hold_new left right hdisjLR pkt hdisjPkt
      dec hlow z zs).mp he
  exact nodup_getElem_not_mem_take hnd hk

end TreeModel

/-! ### 3. Half-step & lazy demand child-prefix laws for nonroot `joinNode`s -/

theorem even_lt_stopStep_iff {V : Type} (xs ys : List V) (j : ℕ) :
    2 * j < stopStep xs ys ↔ j < xs.length ∧ j ≤ ys.length := by
  unfold stopStep
  omega

theorem odd_lt_stopStep_iff {V : Type} (xs ys : List V) (j : ℕ) :
    2 * j + 1 < stopStep xs ys ↔ j < xs.length ∧ j < ys.length := by
  unfold stopStep
  omega

theorem halfStep_child_bounds {V : Type} (xs ys : List V) {t : ℕ}
    (ht : t ≤ stopStep xs ys) :
    (t + 1) / 2 ≤ xs.length ∧ t / 2 ≤ ys.length := by
  unfold stopStep at ht
  omega

/-- Exhaustion dichotomy at `s = stopStep xs ys`: either `xs.length ≤ ys.length` and left exhausts
at even step `2 * xs.length` (after consuming all of `xs` and `ys.take xs.length`), or
`ys.length < xs.length` and right exhausts at odd step `2 * ys.length + 1` (after consuming
`xs.take (ys.length + 1)` and all of `ys`). -/
theorem stopStep_cases {V : Type} (xs ys : List V) :
    (stopStep xs ys = 2 * xs.length ∧ xs.length ≤ ys.length ∧
      (stopStep xs ys + 1) / 2 = xs.length ∧ stopStep xs ys / 2 = xs.length ∧
      xs[stopStep xs ys / 2]? = none) ∨
    (stopStep xs ys = 2 * ys.length + 1 ∧ ys.length < xs.length ∧
      (stopStep xs ys + 1) / 2 = ys.length + 1 ∧ stopStep xs ys / 2 = ys.length ∧
      ys[stopStep xs ys / 2]? = none) := by
  unfold stopStep
  by_cases h : xs.length ≤ ys.length
  · left
    have hmin : min (2 * xs.length) (2 * ys.length + 1) = 2 * xs.length := by omega
    rw [hmin]
    refine ⟨rfl, h, by omega, by omega, List.getElem?_eq_none (by omega)⟩
  · right
    have hlt : ys.length < xs.length := Nat.lt_of_not_le h
    have hmin : min (2 * xs.length) (2 * ys.length + 1) = 2 * ys.length + 1 := by omega
    rw [hmin]
    refine ⟨rfl, hlt, by omega, by omega, List.getElem?_eq_none (by omega)⟩

theorem newp_even_eq {V : Type} (r : V → V → Bool) (xs ys : List V) {j : ℕ}
    (hj : j < xs.length) :
    newp r xs ys (2 * j) =
      ((ys.take j).filter (fun y => r (xs[j]'hj) y)).map (fun y => (xs[j]'hj, y)) := by
  unfold newp
  rw [if_pos (show 2 * j % 2 = 0 by omega), show 2 * j / 2 = j by omega,
    List.getElem?_eq_getElem hj]
  simp

theorem newp_odd_eq {V : Type} (r : V → V → Bool) (xs ys : List V) {j : ℕ}
    (hj : j < ys.length) :
    newp r xs ys (2 * j + 1) =
      ((xs.take (j + 1)).filter (fun x => r x (ys[j]'hj))).map (fun x => (x, ys[j]'hj)) := by
  unfold newp
  rw [if_neg (show ¬ (2 * j + 1) % 2 = 0 by omega), show (2 * j + 1) / 2 = j by omega,
    List.getElem?_eq_getElem hj]
  simp

theorem joinNode_halfStep_even {V : Type} (r : V → V → Bool) (xs ys : List V)
    (hnd_x : xs.Nodup) {j : ℕ} (hj_stop : 2 * j < stopStep xs ys) :
    ∃ hj : j < xs.length,
      j ≤ ys.length ∧
      xs[j]'hj ∉ xs.take j ∧
      xs.take (j + 1) = xs.take j ++ [xs[j]'hj] ∧
      newp r xs ys (2 * j) =
        ((ys.take j).filter (fun y => r (xs[j]'hj) y)).map (fun y => (xs[j]'hj, y)) := by
  obtain ⟨hj_x, hj_y⟩ := (even_lt_stopStep_iff xs ys j).mp hj_stop
  exact ⟨hj_x, hj_y, nodup_getElem_not_mem_take hnd_x hj_x,
    take_add_one_eq_snoc xs hj_x, newp_even_eq r xs ys hj_x⟩

theorem joinNode_halfStep_odd {V : Type} (r : V → V → Bool) (xs ys : List V)
    (hnd_y : ys.Nodup) {j : ℕ} (hj_stop : 2 * j + 1 < stopStep xs ys) :
    ∃ hj : j < ys.length,
      j + 1 ≤ xs.length ∧
      ys[j]'hj ∉ ys.take j ∧
      ys.take (j + 1) = ys.take j ++ [ys[j]'hj] ∧
      newp r xs ys (2 * j + 1) =
        ((xs.take (j + 1)).filter (fun x => r x (ys[j]'hj))).map (fun x => (x, ys[j]'hj)) := by
  obtain ⟨hj_x, hj_y⟩ := (odd_lt_stopStep_iff xs ys j).mp hj_stop
  exact ⟨hj_y, hj_x, nodup_getElem_not_mem_take hnd_y hj_y,
    take_add_one_eq_snoc ys hj_y, newp_odd_eq r xs ys hj_y⟩

/-- At any half-step `t ≤ stopStep xs ys`, the pairs discovered up to `t` depend only on the
drawn child prefixes `xs.take ((t + 1) / 2)` and `ys.take (t / 2)` and match the exact prefix
`zs.take (min (disc agree xs ys t).length newCap)` of the node's final output list `zs`. -/
theorem joinNode_prefix_at_halfStep {V W : Type}
    (agree : V → V → Bool) (xs ys : List V) (newCap : ℕ) (f : V × V → W)
    {t : ℕ} (ht : t ≤ stopStep xs ys) :
    let zs := ((disc agree xs ys (stopStep xs ys)).take newCap).map f
    (t + 1) / 2 ≤ xs.length ∧ t / 2 ≤ ys.length ∧
      disc agree xs ys t = disc agree (xs.take ((t + 1) / 2)) (ys.take (t / 2)) t ∧
      ((disc agree xs ys t).take newCap).map f =
        zs.take (min (disc agree xs ys t).length newCap) := by
  intro zs
  obtain ⟨hbL, hbR⟩ := halfStep_child_bounds xs ys ht
  have hfreeze : disc agree xs ys t =
      disc agree (xs.take ((t + 1) / 2)) (ys.take (t / 2)) t := by
    rw [disc_take_half agree xs ys t t, Nat.min_self]
  refine ⟨hbL, hbR, hfreeze, ?_⟩
  let m := min (disc agree xs ys t).length newCap
  have hm_t : m ≤ (disc agree xs ys t).length := Nat.min_le_left _ _
  have hm_cap : m ≤ newCap := Nat.min_le_right _ _
  have hpre : disc agree xs ys t <+: disc agree xs ys (stopStep xs ys) :=
    disc_prefix agree xs ys ht
  have htake_t : (disc agree xs ys t).take newCap = (disc agree xs ys t).take m := by
    conv_rhs => rw [show m = min newCap (disc agree xs ys t).length from Nat.min_comm _ _]
    rw [← List.take_take]
    have hid : (disc agree xs ys t).take (disc agree xs ys t).length = disc agree xs ys t :=
      List.take_length
    rw [hid]
  have htake_z : zs.take m = ((disc agree xs ys (stopStep xs ys)).take m).map f := by
    dsimp only [zs]
    rw [map_take_eq, List.take_take, Nat.min_eq_left hm_cap]
  rw [htake_t, htake_z, prefix_take_of_le hpre hm_t]

/-- Least half-step `t ≤ s` such that `m ≤ (disc r xs ys t).length` (or `s` if none). -/
def emitStepUpTo {V : Type} (r : V → V → Bool) (xs ys : List V) (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 =>
    if m ≤ (disc r xs ys s).length then emitStepUpTo r xs ys m s else s + 1

/-- Exact stopping half-step `t ≤ stopStep xs ys` needed for a lazy `joinNode` to emit its
first `m` outputs `zs.take m`. -/
def emitHalfStep {V : Type} (r : V → V → Bool) (xs ys : List V) (m : ℕ) : ℕ :=
  emitStepUpTo r xs ys m (stopStep xs ys)

private theorem emitStepUpTo_zero {V : Type} (r : V → V → Bool) (xs ys : List V) :
    ∀ s : ℕ, emitStepUpTo r xs ys 0 s = 0
  | 0 => rfl
  | s + 1 => by
    unfold emitStepUpTo
    rw [if_pos (Nat.zero_le _), emitStepUpTo_zero r xs ys s]

private theorem emitStepUpTo_le {V : Type} (r : V → V → Bool) (xs ys : List V) (m : ℕ) :
    ∀ s : ℕ, emitStepUpTo r xs ys m s ≤ s
  | 0 => le_rfl
  | s + 1 => by
    unfold emitStepUpTo
    split_ifs
    · exact (emitStepUpTo_le r xs ys m s).trans (Nat.le_succ s)
    · exact le_rfl

private theorem le_disc_emitStepUpTo {V : Type} (r : V → V → Bool) (xs ys : List V) {m : ℕ} :
    ∀ {s : ℕ}, m ≤ (disc r xs ys s).length →
      m ≤ (disc r xs ys (emitStepUpTo r xs ys m s)).length
  | 0, hm => hm
  | s + 1, hm => by
    unfold emitStepUpTo
    split_ifs with h
    · exact le_disc_emitStepUpTo r xs ys h
    · exact hm

private theorem disc_lt_of_lt_emitStepUpTo {V : Type} (r : V → V → Bool) (xs ys : List V) {m : ℕ} :
    ∀ {s u : ℕ}, u < emitStepUpTo r xs ys m s → (disc r xs ys u).length < m
  | 0, u, hu => False.elim (Nat.not_lt_zero u hu)
  | s + 1, u, hu => by
    unfold emitStepUpTo at hu
    split_ifs at hu with h
    · exact disc_lt_of_lt_emitStepUpTo r xs ys hu
    · have hus : u ≤ s := Nat.le_of_lt_succ hu
      have hle := (disc_prefix r xs ys hus).length_le
      omega

theorem emitHalfStep_zero {V : Type} (r : V → V → Bool) (xs ys : List V) :
    emitHalfStep r xs ys 0 = 0 :=
  emitStepUpTo_zero r xs ys (stopStep xs ys)

theorem emitHalfStep_le {V : Type} (r : V → V → Bool) (xs ys : List V) (m : ℕ) :
    emitHalfStep r xs ys m ≤ stopStep xs ys :=
  emitStepUpTo_le r xs ys m (stopStep xs ys)

theorem le_disc_emitHalfStep {V : Type} (r : V → V → Bool) (xs ys : List V) {m : ℕ}
    (hm : m ≤ (disc r xs ys (stopStep xs ys)).length) :
    m ≤ (disc r xs ys (emitHalfStep r xs ys m)).length :=
  le_disc_emitStepUpTo r xs ys hm

theorem disc_lt_of_lt_emitHalfStep {V : Type} (r : V → V → Bool) (xs ys : List V) {m u : ℕ}
    (hu : u < emitHalfStep r xs ys m) :
    (disc r xs ys u).length < m :=
  disc_lt_of_lt_emitStepUpTo r xs ys hu

/-- Both discovery orders coincide through the old square of child ranks. -/
theorem disc_take_old_square {V : Type} (r : V → V → Bool) (xs ys : List V) {C t : ℕ}
    (ht : t ≤ 2 * C) :
    disc r (xs.take C) (ys.take C) t = disc r xs ys t := by
  have left : (2 * C + 1) / 2 = C := by omega
  have right : 2 * C / 2 = C := by omega
  simpa only [left, right, Nat.min_eq_left ht] using disc_take_half r xs ys (2 * C) t

/-- Enough old-square pairs make the old and enlarged first-hit times identical. -/
theorem tauH_take_old_square {V : Type} (r : V → V → Bool) (xs ys : List V) {C demand : ℕ}
    (left : C ≤ xs.length) (right : C ≤ ys.length)
    (enough : demand ≤ (disc r xs ys (2 * C)).length) :
    tauH r (xs.take C) (ys.take C) demand = tauH r xs ys demand := by
  have length : (xs.take C).length + (ys.take C).length = 2 * C := by
    simp only [List.length_take, Nat.min_eq_left left, Nat.min_eq_left right]
    omega
  have before (t : ℕ) :
      t < tauH r (xs.take C) (ys.take C) demand ↔ t < tauH r xs ys demand := by
    rw [lt_tauH r (xs.take C) (ys.take C) demand t, lt_tauH r xs ys demand t, length]
    constructor
    · rintro ⟨time, fewer⟩
      rw [disc_take_old_square r xs ys time.le] at fewer
      exact ⟨by omega, fewer⟩
    · rintro ⟨_, fewer⟩
      have time : t < 2 * C := by
        by_contra late
        have count := (disc_prefix r xs ys (Nat.le_of_not_gt late)).length_le
        omega
      exact ⟨time, (disc_take_old_square r xs ys time.le).symm ▸ fewer⟩
  exact le_antisymm
    (Nat.le_of_not_gt fun h => (Nat.lt_irrefl _) ((before _).mp h))
    (Nat.le_of_not_gt fun h => (Nat.lt_irrefl _) ((before _).mpr h))

/-- The same comparison for the lazy traversal with its explicit exhaustion time. -/
theorem emitHalfStep_take_old_square {V : Type} (r : V → V → Bool) (xs ys : List V)
    {C demand : ℕ} (left : C ≤ xs.length) (right : C ≤ ys.length)
    (enough : demand ≤ (disc r xs ys (2 * C)).length) :
    emitHalfStep r (xs.take C) (ys.take C) demand = emitHalfStep r xs ys demand := by
  let old := emitHalfStep r (xs.take C) (ys.take C) demand
  let installed := emitHalfStep r xs ys demand
  have oldEnd : stopStep (xs.take C) (ys.take C) = 2 * C := by
    simp only [stopStep, List.length_take, Nat.min_eq_left left, Nat.min_eq_left right,
      Nat.min_eq_left (Nat.le_succ _)]
  have oldEnough : demand ≤
      (disc r (xs.take C) (ys.take C) (stopStep (xs.take C) (ys.take C))).length := by
    rw [oldEnd, disc_take_old_square r xs ys le_rfl]
    exact enough
  have installedEnough : demand ≤ (disc r xs ys (stopStep xs ys)).length :=
    enough.trans (disc_prefix r xs ys (two_mul_le_stopStep xs ys left right)).length_le
  have oldBound : old ≤ 2 * C := by
    simpa only [old, oldEnd] using emitHalfStep_le r (xs.take C) (ys.take C) demand
  have hitAtOld : demand ≤ (disc r xs ys old).length := by
    rw [← disc_take_old_square r xs ys oldBound]
    exact le_disc_emitHalfStep r (xs.take C) (ys.take C) oldEnough
  have installedLE : installed ≤ old := Nat.le_of_not_gt fun lt =>
    (not_lt_of_ge hitAtOld) (disc_lt_of_lt_emitHalfStep r xs ys lt)
  have hitAtInstalled : demand ≤ (disc r (xs.take C) (ys.take C) installed).length := by
    rw [disc_take_old_square r xs ys (installedLE.trans oldBound)]
    exact le_disc_emitHalfStep r xs ys installedEnough
  exact le_antisymm
    (Nat.le_of_not_gt fun lt =>
      (not_lt_of_ge hitAtInstalled) (disc_lt_of_lt_emitHalfStep r (xs.take C) (ys.take C) lt))
    installedLE

/-- Exact lazy demand decomposition for any demanded prefix `m ≤ zs.length` of a `joinNode`:
identifies the exact child prefixes `xs.take ((t + 1) / 2)` and `ys.take (t / 2)` drawn at
`t = emitHalfStep agree xs ys m`, and when `0 < m`, splits `zs.take m` into `t - 1` drained
half-steps plus a nonempty prefix of the active half-step `newp agree xs ys (t - 1)`. -/
theorem joinNode_lazy_demand_decomp {V W : Type}
    (agree : V → V → Bool) (xs ys : List V) (newCap : ℕ) (f : V × V → W)
    {m : ℕ}
    (hm : m ≤ (((disc agree xs ys (stopStep xs ys)).take newCap).map f).length) :
    let zs := ((disc agree xs ys (stopStep xs ys)).take newCap).map f
    let t := emitHalfStep agree xs ys m
    t ≤ stopStep xs ys ∧
    (t + 1) / 2 ≤ xs.length ∧ t / 2 ≤ ys.length ∧
    zs.take m = ((disc agree (xs.take ((t + 1) / 2)) (ys.take (t / 2)) t).take m).map f ∧
    (0 < m →
      0 < t ∧ t - 1 < stopStep xs ys ∧
      (disc agree xs ys (t - 1)).length < m ∧
      m ≤ (disc agree xs ys t).length ∧
      zs.take m =
        (disc agree xs ys (t - 1)).map f ++
          ((newp agree xs ys (t - 1)).take (m - (disc agree xs ys (t - 1)).length)).map f) := by
  intro zs t
  have hm_len : m ≤ min newCap (disc agree xs ys (stopStep xs ys)).length := by
    simpa [zs, List.length_map, List.length_take] using hm
  have hm_cap : m ≤ newCap := hm_len.trans (Nat.min_le_left _ _)
  have hm_disc : m ≤ (disc agree xs ys (stopStep xs ys)).length :=
    hm_len.trans (Nat.min_le_right _ _)
  have ht_le : t ≤ stopStep xs ys := emitHalfStep_le agree xs ys m
  obtain ⟨hbL, hbR⟩ := halfStep_child_bounds xs ys ht_le
  have hm_t : m ≤ (disc agree xs ys t).length := le_disc_emitHalfStep agree xs ys hm_disc
  have hpre : disc agree xs ys t <+: disc agree xs ys (stopStep xs ys) :=
    disc_prefix agree xs ys ht_le
  have hzs_take : zs.take m = ((disc agree xs ys t).take m).map f := by
    dsimp only [zs]
    rw [map_take_eq, List.take_take, Nat.min_eq_left hm_cap, prefix_take_of_le hpre hm_t]
  have hfreeze : disc agree xs ys t =
      disc agree (xs.take ((t + 1) / 2)) (ys.take (t / 2)) t := by
    rw [disc_take_half agree xs ys t t, Nat.min_self]
  refine ⟨ht_le, hbL, hbR, by rw [hzs_take, ← hfreeze], ?_⟩
  intro hm_pos
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := Nat.eq_zero_of_not_pos h0
    rw [ht0] at hm_t
    simp [disc] at hm_t
    omega
  have hpred_lt : t - 1 < stopStep xs ys := by omega
  have hlt_pred : (disc agree xs ys (t - 1)).length < m :=
    disc_lt_of_lt_emitHalfStep agree xs ys (show t - 1 < t by omega)
  refine ⟨ht_pos, hpred_lt, hlt_pred, hm_t, ?_⟩
  rw [hzs_take]
  have ht_succ : t = (t - 1) + 1 := by omega
  conv_lhs => rw [ht_succ, disc]
  rw [take_append_ge _ _ hlt_pred.le, List.map_append]

/-! ### 4. Root-to-descendant entry (`RootModel.good_descendants` & bucket-prefix caps) -/

namespace RootModel

variable {Q V : Type} {i : Fin 4} (M : RootModel Q V i)

/-- Under `¬ M.ovfOf z`, every prefix `L.take m` and `R.take m` of the two root-child label
lists has at most `256` entries in every root bucket `b < rowMod i.val` (directly discharging
the `≤ 256` capacity premise of `Directory.insert` at every root-child insertion). -/
theorem not_ovf_prefix_bucket_le (z : Q → Ans) (hno : ¬ M.ovfOf z)
    {xsL xsR : List V}
    (hL : M.left.evalPhys z = some xsL) (hR : M.right.evalPhys z = some xsR)
    (b : ℕ) (hb : b < rowMod i.val) (m : ℕ) :
    (((xsL.map M.toLabel).take m).filter
      (fun x => decide (x.val % 2 ^ 120 % rowMod i.val = b))).length ≤ 256 ∧
    (((xsR.map M.toLabel).take m).filter
      (fun x => decide (x.val % 2 ^ 120 % rowMod i.val = b))).length ≤ 256 := by
  have hovf_eq : M.ovfOf z ↔
      (∃ b' < rowMod i.val,
        257 ≤ ((xsL.map M.toLabel).filter
          (fun x => decide (x.val % 2 ^ 120 % rowMod i.val = b'))).length) ∨
      (∃ b' < rowMod i.val,
        257 ≤ ((xsR.map M.toLabel).filter
          (fun x => decide (x.val % 2 ^ 120 % rowMod i.val = b'))).length) := by
    unfold ovfOf
    rw [M.rawPhys_some z xsL xsR hL hR]
    rfl
  have hL_full : ((xsL.map M.toLabel).filter
      (fun x => decide (x.val % 2 ^ 120 % rowMod i.val = b))).length ≤ 256 := by
    by_contra hgt
    exact hno (hovf_eq.mpr (Or.inl ⟨b, hb, by omega⟩))
  have hR_full : ((xsR.map M.toLabel).filter
      (fun x => decide (x.val % 2 ^ 120 % rowMod i.val = b))).length ≤ 256 := by
    by_contra hgt
    exact hno (hovf_eq.mpr (Or.inr ⟨b, hb, by omega⟩))
  exact ⟨(filter_take_length_le _ _ m).trans hL_full,
    (filter_take_length_le _ _ m).trans hR_full⟩

/-- Complete top-down entry theorem from `(M.rootOf z).Good i`: unpacks both root-child
`evalPhys = some` lists `xsL, xsR`, their `Nodup` and old/new capacity bounds, exact `(M.rootOf z)`
left/right stopped prefixes, fresh-draw non-membership `L[j] ∉ L.take j` and `R[j] ∉ R.take j`,
and exact stopped alternating discovery order. -/
theorem good_descendants [DecidableEq Q] (z : Q → Ans) (hg : (M.rootOf z).Good i) :
    ∃ xsL xsR : List V,
      M.left.evalPhys z = some xsL ∧
      M.right.evalPhys z = some xsR ∧
      xsL.Nodup ∧ oldWidth i.val ≤ xsL.length ∧ xsL.length ≤ width i.val ∧
      xsR.Nodup ∧ oldWidth i.val ≤ xsR.length ∧ xsR.length ≤ width i.val ∧
      let L := xsL.map M.toLabel
      let R := xsR.map M.toLabel
      let s := stopStep L R
      L.Nodup ∧ R.Nodup ∧
      (s + 1) / 2 ≤ L.length ∧ s / 2 ≤ R.length ∧
      (M.rootOf z).left = L.take ((s + 1) / 2) ∧
      (M.rootOf z).right = R.take (s / 2) ∧
      (M.rootOf z).agree = rootAgree i ∧
      (M.rootOf z).order i = ((disc (rootAgree i) L R s).map pack).take (offers i.val) ∧
      (∀ (j : ℕ) (hj : j < L.length), L[j]'hj ∉ L.take j) ∧
      (∀ (j : ℕ) (hj : j < R.length), R[j]'hj ∉ R.take j) := by
  obtain ⟨xsL, xsR, hL, hR, hndL0, hndR0, holdL, holdR⟩ := M.good_no_twins z hg
  have hnewL : xsL.length ≤ width i.val := by
    rw [← M.left_new]; exact (M.left.phys_spec z xsL hL).2.2
  have hnewR : xsR.length ≤ width i.val := by
    rw [← M.right_new]; exact (M.right.phys_spec z xsR hR).2.2
  let L := xsL.map M.toLabel
  let R := xsR.map M.toLabel
  let s := stopStep L R
  have hndL : L.Nodup := hndL0.map M.toLabel.injective
  have hndR : R.Nodup := hndR0.map M.toLabel.injective
  obtain ⟨hbL, hbR⟩ := halfStep_child_bounds L R (le_rfl : s ≤ stopStep L R)
  have hroot : M.rootOf z = ⟨L.take ((s + 1) / 2), R.take (s / 2), rootAgree i⟩ := by
    unfold rootOf
    rw [M.rawPhys_some z xsL xsR hL hR]
    rfl
  refine ⟨xsL, xsR, hL, hR, hndL0, holdL, hnewL, hndR0, holdR, hnewR,
    hndL, hndR, hbL, hbR,
    by rw [hroot], by rw [hroot], by rw [hroot],
    M.rootOf_order_eq_stopped z xsL xsR hL hR,
    fun j hj => nodup_getElem_not_mem_take hndL hj,
    fun j hj => nodup_getElem_not_mem_take hndR hj⟩

end RootModel

#print axioms take_add_one_eq_snoc
#print axioms nodup_getElem_not_mem_take
#print axioms nodup_ne_prior
#print axioms TreeModel.unchanged_evalPhys_length
#print axioms TreeModel.singleTip_evalPhys_eq_some
#print axioms TreeModel.singleTip_prefix_eq
#print axioms TreeModel.singleTip_fresh_at
#print axioms TreeModel.doubleTip_evalPhys_eq_some
#print axioms TreeModel.doubleTip_prefix_eq
#print axioms TreeModel.doubleTip_fresh_at
#print axioms TreeModel.unaryStep_evalPhys_eq_some
#print axioms TreeModel.unaryStep_take_eq
#print axioms TreeModel.unaryStep_descendant
#print axioms TreeModel.unaryStep_fresh_at
#print axioms TreeModel.joinNode_evalPhys_eq_some
#print axioms TreeModel.joinNode_descendant
#print axioms TreeModel.joinNode_fresh_at
#print axioms stopStep_cases
#print axioms joinNode_halfStep_even
#print axioms joinNode_halfStep_odd
#print axioms joinNode_prefix_at_halfStep
#print axioms emitHalfStep_le
#print axioms le_disc_emitHalfStep
#print axioms disc_lt_of_lt_emitHalfStep
#print axioms joinNode_lazy_demand_decomp
#print axioms RootModel.not_ovf_prefix_bucket_le
#print axioms RootModel.good_descendants

end
#print axioms disc_take_old_square
#print axioms tauH_take_old_square
#print axioms emitHalfStep_take_old_square
end Uniform2752.GiveUp.LogRows.Orders
