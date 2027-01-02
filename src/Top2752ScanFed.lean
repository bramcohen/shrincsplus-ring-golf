import Top2752ScanTapeCalls
import Top2752ScanNode
import HashSwap
import Top2752ScanBlocks

/-!
# The 2,752 HT3 first pass under the swap tape

Status: proves that under a hash answering each fresh slot query by the tape, the first pass
picks and makes exactly the experiment's `reads` calls; not shown: the swap equiv and split
(`fedSlot` is the input HashSwap's `fed` gives), the tape from the sample space (`Env`,
`LabTape` are inputs), the recovery pass, blocks per call.

Statement. `Slot c k` is a node `1 ≤ c < 824` with `k < capAt c`; its slot query is
`Q τ T c k` (`Top2752ScanTape`). For a set `D` and a node classifier `node`,
`cntL D node c X` counts the queries of `X` in `D` at node `c` (HashSwap's `count`).

Inputs, each named:
* `Env τ T D node A0`: every slot query is in `D` and classified at its node (`nodeQ`, `inDQ`;
  `scanNode` does this by `Q_node`); no query of the history `A0` before the pass is in `D` and
  classified (`off`); the tape is `Rich` and has `NoTwins`.
* `fedSlot`: whenever the pass's history under `h` is `X ++ q :: B` with `q ∈ D` at node `c` and
  `cntL c X < capAt c`, `h q = τ c (cntL c X)`. This is HashSwap's `fed` on the slot `(c, count)`.
* `LabTape τ 1 tree (experiment.tape a)` (`Top2752ScanTapeCalls`).

Results:
* `agree_run`: two hashes that agree on the history and on each fresh query of one run give
  the same history, value and calls.
* `found_nodup`, `Q_inj`: at one node, different entries have different slot queries.
* `fillP_logs`, `nextP_logs`: under a fed tape, each query the pass adds to the history is the
  next slot query of its node (`Good`), and the count at each node is its entries (`ent`).
* `patch`, `fed_patch`: the hash answering every slot query by the tape is fed.
* `firstPass_swap`: under `Env`, `fedSlot` and `LabTape`, `firstPass T` picks a pair under `h`
  and `calls h (firstPass T) = Allowance.reads a`. The run under `h` is the run under `patch`,
  since the two agree on each fresh query: that query is the next slot query of its node.
-/

namespace Alias29.U2752.Top.Tape
open ShrincsGolf OracleComp
open Alias29.Images.FieldTree (Node merkleNodeOf)
open Alias29.U2752.Top
open Alias29.Contest (calls calls_bind calls_pure)
open Alias29.Swap (hist hist_prefix)
set_option autoImplicit false

/-! ### Runs that agree on their fresh queries -/

section Runs
variable (g : Hash)

theorem hist_bind {α β : Type} (p : OracleComp HashSpec α) (k : α → OracleComp HashSpec β) :
    ∀ A, hist g (p >>= k) A = hist g (k (evalWithAnswerFn g p)) (hist g p A) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro A; rw [pure_bind]; rfl
  | query_bind q f ih =>
    intro A
    rw [bind_assoc, evalWithAnswerFn_bind]
    exact ih (g q) _

variable (h : Hash)

/-- Two hashes that agree on the history and on each fresh query of one run give the same run. -/
theorem agree_run {α : Type} (p : OracleComp HashSpec α) :
    ∀ A : List Query, (∀ q ∈ A, h q = g q) →
      (∀ L1 q L2 L2', hist g p A = A ++ L1 ++ q :: L2 → hist h p A = A ++ L1 ++ q :: L2' →
        h q = g q) →
      hist h p A = hist g p A ∧ evalWithAnswerFn h p = evalWithAnswerFn g p ∧ calls h p = calls g p := by
  induction p using OracleComp.inductionOn with
  | pure a => intro A _ _; exact ⟨rfl, rfl, rfl⟩
  | query_bind q k ih =>
    intro A h0 hf
    have hq : h q = g q := by
      by_cases m : q ∈ A
      · exact h0 q m
      · obtain ⟨r1, e1⟩ := hist_prefix g (k (g q)) (A ++ [q])
        obtain ⟨r2, e2⟩ := hist_prefix h (k (h q)) (A ++ [q])
        refine hf [] q r1 r2 ?_ ?_
        · change hist g (k (g q)) (if q ∈ A then A else A ++ [q]) = _
          rw [if_neg m, e1]; simp
        · change hist h (k (h q)) (if q ∈ A then A else A ++ [q]) = _
          rw [if_neg m, e2]; simp
    change hist h (k (h q)) (if q ∈ A then A else A ++ [q]) =
        hist g (k (g q)) (if q ∈ A then A else A ++ [q]) ∧
      evalWithAnswerFn h (k (h q)) = evalWithAnswerFn g (k (g q)) ∧
      1 + calls h (k (h q)) = 1 + calls g (k (g q))
    rw [hq]
    have := ih (g q) (if q ∈ A then A else A ++ [q]) ?_ ?_
    · exact ⟨this.1, this.2.1, by rw [this.2.2]⟩
    · intro r hr
      split at hr
      · exact h0 r hr
      · rcases List.mem_append.mp hr with hr | hr
        · exact h0 r hr
        · rw [List.mem_singleton.mp hr]; exact hq
    · intro L1 r L2 L2' e1 e2
      by_cases m : q ∈ A
      · simp only [if_pos m] at e1 e2
        refine hf L1 r L2 L2' ?_ ?_
        · change hist g (k (g q)) (if q ∈ A then A else A ++ [q]) = _
          rw [if_pos m, e1]
        · change hist h (k (h q)) (if q ∈ A then A else A ++ [q]) = _
          rw [if_pos m, hq, e2]
      · simp only [if_neg m] at e1 e2
        refine hf ([q] ++ L1) r L2 L2' ?_ ?_
        · change hist g (k (g q)) (if q ∈ A then A else A ++ [q]) = _
          rw [if_neg m, e1]; simp
        · change hist h (k (h q)) (if q ∈ A then A else A ++ [q]) = _
          rw [if_neg m, hq, e2]; simp

end Runs

/-! ### The slot queries are distinct -/

section Distinct
variable {τ : Nat → Nat → BitVec 256}

/-- The read at which a pair is found. -/
def readOf (p : Nat × Nat) : Nat := if p.2 < p.1 then 2 * p.1 else 2 * p.2 + 1

theorem newP_readOf (j t : Nat) (X Y : List Ent) : ∀ p ∈ newP j X Y t, readOf p = t := by
  intro p hp
  unfold newP at hp
  split_ifs at hp with ev
  · split at hp
    · exact absurd hp List.not_mem_nil
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have := List.mem_range.mp (List.mem_filter.mp hi).1
      unfold readOf; simp only; rw [if_pos (by omega)]; omega
  · split at hp
    · exact absurd hp List.not_mem_nil
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have := List.mem_range.mp (List.mem_filter.mp hi).1
      unfold readOf; simp only; rw [if_neg (by omega)]; omega

theorem newP_nodup (j t : Nat) (X Y : List Ent) : (newP j X Y t).Nodup := by
  unfold newP
  split_ifs with ev
  · split
    · exact List.nodup_nil
    · refine List.Nodup.map (fun a b e => ?_) (List.nodup_range.filter _)
      simpa using e
  · split
    · exact List.nodup_nil
    · refine List.Nodup.map (fun a b e => ?_) (List.nodup_range.filter _)
      simpa using e

theorem found_nodup (j s : Nat) : (found τ j s).Nodup := by
  induction s with
  | zero => exact List.nodup_nil
  | succ s ih =>
    rw [found_succ]
    refine List.nodup_append.mpr ⟨ih, newP_nodup _ _ _ _, fun a ha b hb e => ?_⟩
    subst e
    have r1 := newP_readOf _ _ _ _ a hb
    have := found_bounds j s a ha
    unfold readOf at r1
    split_ifs at r1 <;> omega

theorem found_inj {j s k k' : Nat} (hk : k < (found τ j s).length) (hk' : k' < (found τ j s).length)
    (e : (found τ j s).getD k (0, 0) = (found τ j s).getD k' (0, 0)) : k = k' := by
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk'] at e
  exact (List.Nodup.getElem_inj_iff (found_nodup j s)).mp e

variable (T : List (Node × Node × Node))

/-- A slot of the tape: a node `1 ≤ c < 824` and an entry `k < capAt c`. -/
def Slot (c k : Nat) : Prop := 1 ≤ c ∧ c < 824 ∧ k < capAt c

theorem Q_node {c k : Nat} (hs : Slot c k) : scanNode (Q τ T c k) = some c := by
  obtain ⟨h1, h2, -⟩ := hs
  by_cases hc : 412 ≤ c
  · rw [Q_tip T hc]; exact scanNode_tipQuery hc h2 _ _
  · rw [Q_join T (by omega)]; exact scanNode_joinQuery h1 (by omega) _ _

theorem capAt_le_five {c : Nat} (hc : 412 ≤ c) : capAt c ≤ 5 := by rw [capAt_tip hc]

/-- At one node, the slot queries of different entries differ. -/
theorem Q_inj (rich : Rich τ) (nt : NoTwins τ) {c k k' : Nat} (hs : Slot c k) (hs' : Slot c k')
    (e : Q τ T c k = Q τ T c k') : k = k' := by
  obtain ⟨h1, h2, hk⟩ := hs
  obtain ⟨-, -, hk'⟩ := hs'
  by_cases hc : 412 ≤ c
  · rw [Q_tip T hc, Q_tip T hc] at e
    have := capAt_le_five hc
    exact (tipQuery_inj hc h2 hc h2 (by omega) (by omega) e).2.1
  · have hc' : c < 412 := by omega
    rw [Q_join T hc', Q_join T hc'] at e
    obtain ⟨-, ea, eb⟩ := joinQuery_inj h1 hc' h1 hc' e
    have r := rich c h1 hc'
    have cc := child_caps h1 hc'
    have mk : ∀ k, k < (found τ c (capAt (2 * c) + capAt (2 * c + 1))).length →
        (found τ c (capAt (2 * c) + capAt (2 * c + 1))).getD k (0, 0) ∈
          found τ c (capAt (2 * c) + capAt (2 * c + 1)) := fun k hk => by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    obtain ⟨b1, b2⟩ := found_bounds c _ _ (mk k (by omega))
    obtain ⟨b1', b2'⟩ := found_bounds c _ _ (mk k' (by omega))
    have p1 := nt (2 * c) (by omega) (by omega) _ _ (by omega) (by omega) ea
    have p2 := nt (2 * c + 1) (by omega) (by omega) _ _ (by omega) (by omega) eb
    exact found_inj (by omega) (by omega) (Prod.ext p1 p2)

end Distinct

/-! ### The history of the first pass on a fed tape -/

section Log
variable {τ : Nat → Nat → BitVec 256} (T : List (Node × Node × Node)) (D : Finset Query)
  (node : Query → Option Nat) (A0 : List Query)

/-- Queries of `L` in `D` classified at node `c`. -/
def cntL (c : Nat) (L : List Query) : Nat := L.countP fun r => decide (r ∈ D ∧ node r = some c)

variable (τ) in
/-- Each query of the log is the next slot query of its node. -/
def Good (L : List Query) : Prop :=
  ∀ i (hi : i < L.length), ∃ c, Slot c (cntL D node c (L.take i)) ∧
    L[i] = Q τ T c (cntL D node c (L.take i))

variable (τ) in
/-- The facts the log needs: slot queries are in `D` at their node, the start `A0` holds no
classified query of `D`, and the tape is rich with no twins. -/
structure Env : Prop where
  nodeQ : ∀ c k, Slot c k → node (Q τ T c k) = some c
  inDQ : ∀ c k, Slot c k → Q τ T c k ∈ D
  off : ∀ q ∈ A0, ∀ c, ¬ (q ∈ D ∧ node q = some c)
  rich : Rich τ
  nt : NoTwins τ

variable {T D node A0}

theorem cntL_append (c : Nat) (L M : List Query) :
    cntL D node c (L ++ M) = cntL D node c L + cntL D node c M := List.countP_append ..

theorem cntL_nil (c : Nat) : cntL D node c [] = 0 := rfl

theorem cntL_slot (env : Env τ T D node A0) {c k : Nat} (hs : Slot c k) (c' : Nat) :
    cntL D node c' [Q τ T c k] = if c' = c then 1 else 0 := by
  unfold cntL
  rw [List.countP_singleton]
  have h1 := env.inDQ c k hs
  have h2 := env.nodeQ c k hs
  by_cases e : c' = c
  · subst e; simp [h1, h2]
  · simp [h1, h2, e, Ne.symm e]

theorem cntL_off (env : Env τ T D node A0) (c : Nat) : cntL D node c A0 = 0 := by
  unfold cntL
  rw [List.countP_eq_zero]
  intro q hq
  simpa using env.off q hq c

theorem fresh (env : Env τ T D node A0) {L : List Query} (gd : Good τ T D node L) {c : Nat}
    (hs : Slot c (cntL D node c L)) : Q τ T c (cntL D node c L) ∉ A0 ++ L := by
  intro m
  rcases List.mem_append.mp m with m | m
  · exact env.off _ m c ⟨env.inDQ _ _ hs, env.nodeQ _ _ hs⟩
  · obtain ⟨i, hi, e⟩ := List.getElem_of_mem m
    obtain ⟨c', hs', e'⟩ := gd i hi
    rw [e] at e'
    have hc : c = c' := by
      have := env.nodeQ _ _ hs
      rw [e', env.nodeQ _ _ hs'] at this
      exact (Option.some.inj this).symm
    subst hc
    have ek := Q_inj T env.rich env.nt hs' hs e'.symm
    have split : L = L.take i ++ L[i] :: L.drop (i + 1) := by simp
    have : cntL D node c L = cntL D node c (L.take i) + 1 + cntL D node c (L.drop (i + 1)) := by
      conv_lhs => rw [split]
      rw [cntL_append, show L[i] :: L.drop (i + 1) = [L[i]] ++ L.drop (i + 1) from rfl, cntL_append,
        e, cntL_slot env hs, if_pos rfl]
      omega
    omega

theorem good_snoc {L : List Query} (gd : Good τ T D node L) {c : Nat}
    (hs : Slot c (cntL D node c L)) : Good τ T D node (L ++ [Q τ T c (cntL D node c L)]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_ge i L.length with lt | ge
  · rw [List.take_append_of_le_length (by omega), List.getElem_append_left lt]
    exact gd i lt
  · have e : i = L.length := by omega
    subst e
    rw [List.take_left' rfl, List.getElem_append_right (by omega)]
    exact ⟨c, hs, by simp⟩

/-- Entries at node `c` in a state. -/
def ent : Shape → St → Nat → Nat
  | .tip j, .tip es, c => if c = j then es.length else 0
  | .join j tl tr, .join es l r _ _, c => (if c = j then es.length else 0) + ent tl l c + ent tr r c
  | _, _, _ => 0

theorem ent_out : ∀ {S : Shape} (st : St) {c : Nat}, c ∉ S.nodes → ent S st c = 0
  | .tip j, .tip es, c, h => by
    simp only [Shape.nodes, List.mem_singleton] at h; simp [ent, h]
  | .join j tl tr, .join es l r _ _, c, h => by
    simp only [Shape.nodes, List.mem_cons, List.mem_append, not_or] at h
    simp [ent, h.1, ent_out l h.2.1, ent_out r h.2.2]
  | .tip _, .join _ _ _ _ _, _, _ => rfl
  | .join _ _ _, .tip _, _, _ => rfl

theorem ent_self : ∀ {S : Shape} {st : St}, Inv τ S st → S.nodes.Nodup →
    ent S st (idx S) = st.es.length
  | .tip j, .tip es, _, _ => by simp [ent, idx, St.es]
  | .join j tl tr, .join es l r _ _, _, nd => by
    simp only [Shape.nodes, List.nodup_cons, List.mem_append, not_or] at nd
    simp [ent, idx, St.es, ent_out l nd.1.1, ent_out r nd.1.2]
  | .tip _, .join _ _ _ _ _, hI, _ => hI.elim
  | .join _ _ _, .tip _, hI, _ => hI.elim

theorem hist_pure (g : Hash) {α : Type} (a : α) (A : List Query) : hist g (pure a) A = A := rfl

theorem hist_hQuery (g : Hash) (q : Query) (A : List Query) :
    hist g (Alias29.Contest.hQuery q) A = if q ∈ A then A else A ++ [q] := rfl

end Log

/-! ### The log through the scan -/

section Steps
variable {τ : Nat → Nat → BitVec 256} {T : List (Node × Node × Node)} {D : Finset Query}
  {node : Query → Option Nat} {A0 : List Query} (g : Hash)

variable (τ T D node A0) in
/-- A child step adds to the log the slot queries of the entries it makes, at its own nodes. -/
def Logs (S : Shape) (n : St → OracleComp HashSpec (Bool × St)) : Prop :=
  ∀ st L, Inv τ S st → st.es.length < S.cap → Good τ T D node L →
    (∀ c ∈ S.nodes, cntL D node c L = ent S st c) →
    ∃ L', hist g (n st) (A0 ++ L) = A0 ++ L ++ L' ∧ Good τ T D node (L ++ L') ∧
      (∀ c ∈ S.nodes, cntL D node c (L ++ L') = ent S (evalWithAnswerFn g (n st)).2 c) ∧
      (∀ c, c ∉ S.nodes → cntL D node c L' = 0)

theorem fillP_logs (j : Nat) (h1 : 1 ≤ j) (h2 : j < 412) (tl tr : Shape) (wl : WF tl) (wr : WF tr)
    (il : idx tl = 2 * j) (ir : idx tr = 2 * j + 1)
    (nl nr : St → OracleComp HashSpec (Bool × St)) (gl : Grows τ g tl nl) (gr : Grows τ g tr nr)
    (ll : Logs τ T D node A0 g tl nl) (lr : Logs τ T D node A0 g tr nr)
    (dis : ∀ c ∈ tl.nodes, c ∉ tr.nodes)
    (d : List (Nat × Nat))
    (rich : d.length < (found τ j (capAt (2 * j) + capAt (2 * j + 1))).length) :
    ∀ (f : Nat) (x : Half) (L : List Query), HInv τ j tl tr d x →
      capAt (2 * j) + capAt (2 * j + 1) ≤ x.s + f → Good τ T D node L →
      (∀ c ∈ tl.nodes, cntL D node c L = ent tl x.l c) →
      (∀ c ∈ tr.nodes, cntL D node c L = ent tr x.r c) →
      ∃ L', hist g (fillP j nl nr f x) (A0 ++ L) = A0 ++ L ++ L' ∧ Good τ T D node (L ++ L') ∧
        (∀ c ∈ tl.nodes, cntL D node c (L ++ L') = ent tl (evalWithAnswerFn g (fillP j nl nr f x)).2.l c) ∧
        (∀ c ∈ tr.nodes, cntL D node c (L ++ L') = ent tr (evalWithAnswerFn g (fillP j nl nr f x)).2.r c) ∧
        (∀ c, c ∉ tl.nodes → c ∉ tr.nodes → cntL D node c L' = 0) := by
  have cc := child_caps h1 h2
  have capl : tl.cap = capAt (2 * j) := by rw [cap_wf wl, il]
  have capr : tr.cap = capAt (2 * j + 1) := by rw [cap_wf wr, ir]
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
    intro x L _ _ gd cl cr
    refine ⟨[], by rw [List.append_nil]; rfl, by rwa [List.append_nil], ?_, ?_, fun _ _ _ => rfl⟩
    · intro c hc; rw [List.append_nil]; exact cl c hc
    · intro c hc; rw [List.append_nil]; exact cr c hc
  | succ f ih =>
    intro x L hx hf gd cl cr
    by_cases hq : x.q = []
    · have lt := short x hx hq
      obtain ⟨il', ir', xll, xlr, hs, e⟩ := hx
      rw [hq, List.append_nil] at e
      by_cases ev : x.s % 2 = 0
      · -- read the left child
        obtain ⟨g1, g2, g3⟩ := gl x.l il' (by rw [capl]; omega)
        obtain ⟨L1, k1, k2, k3, k4⟩ := ll x.l L il' (by rw [capl]; omega) gd cl
        let y : Half := ⟨(evalWithAnswerFn g (nl x.l)).2, x.r, x.s + 1,
          newP j (evalWithAnswerFn g (nl x.l)).2.es x.r.es x.s⟩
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
        have eq1 : fillP j nl nr (f + 1) x = nl x.l >>= fun r =>
            if r.1 then fillP j nl nr f ⟨r.2, x.r, x.s + 1, newP j r.2.es x.r.es x.s⟩
            else pure (false, { x with l := r.2 }) := by
          conv_lhs => unfold fillP
          rw [if_neg (by simp [hq]), if_pos ev]
        have hh : hist g (fillP j nl nr (f + 1) x) (A0 ++ L) = hist g (fillP j nl nr f y) (A0 ++ L ++ L1) := by
          rw [eq1, hist_bind, k1, if_pos g1]
        have he : evalWithAnswerFn g (fillP j nl nr (f + 1) x) = evalWithAnswerFn g (fillP j nl nr f y) := by
          rw [eq1, evalWithAnswerFn_bind, if_pos g1]
        obtain ⟨L2, m1, m2, m3, m4, m5⟩ := ih y (L ++ L1) hy (by simp only [y]; omega) k2 k3
          (fun c hc => by
            show _ = ent tr x.r c
            rw [cntL_append, cr c hc, k4 c (fun h => dis c h hc), Nat.add_zero])
        refine ⟨L1 ++ L2, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hh, List.append_assoc A0 L L1, m1]; simp only [List.append_assoc]
        · rw [← List.append_assoc]; exact m2
        · intro c hc; rw [he, ← List.append_assoc]; exact m3 c hc
        · intro c hc; rw [he, ← List.append_assoc]; exact m4 c hc
        · intro c c1 c2; rw [cntL_append, k4 c c1, m5 c c1 c2]
      · -- read the right child
        obtain ⟨g1, g2, g3⟩ := gr x.r ir' (by rw [capr]; omega)
        obtain ⟨L1, k1, k2, k3, k4⟩ := lr x.r L ir' (by rw [capr]; omega) gd cr
        let y : Half := ⟨x.l, (evalWithAnswerFn g (nr x.r)).2, x.s + 1,
          newP j x.l.es (evalWithAnswerFn g (nr x.r)).2.es x.s⟩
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
        have eq1 : fillP j nl nr (f + 1) x = nr x.r >>= fun r =>
            if r.1 then fillP j nl nr f ⟨x.l, r.2, x.s + 1, newP j x.l.es r.2.es x.s⟩
            else pure (false, { x with r := r.2 }) := by
          conv_lhs => unfold fillP
          rw [if_neg (by simp [hq]), if_neg ev]
        have hh : hist g (fillP j nl nr (f + 1) x) (A0 ++ L) = hist g (fillP j nl nr f y) (A0 ++ L ++ L1) := by
          rw [eq1, hist_bind, k1, if_pos g1]
        have he : evalWithAnswerFn g (fillP j nl nr (f + 1) x) = evalWithAnswerFn g (fillP j nl nr f y) := by
          rw [eq1, evalWithAnswerFn_bind, if_pos g1]
        obtain ⟨L2, m1, m2, m3, m4, m5⟩ := ih y (L ++ L1) hy (by simp only [y]; omega) k2
          (fun c hc => by
            show _ = ent tl x.l c
            rw [cntL_append, cl c hc, k4 c (dis c hc), Nat.add_zero]) k3
        refine ⟨L1 ++ L2, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hh, List.append_assoc A0 L L1, m1]; simp only [List.append_assoc]
        · rw [← List.append_assoc]; exact m2
        · intro c hc; rw [he, ← List.append_assoc]; exact m3 c hc
        · intro c hc; rw [he, ← List.append_assoc]; exact m4 c hc
        · intro c c1 c2; rw [cntL_append, k4 c c2, m5 c c1 c2]
    · have eq1 : fillP j nl nr (f + 1) x = pure (true, x) := by
        conv_lhs => unfold fillP
        rw [if_pos (by simpa using hq)]
      refine ⟨[], by rw [eq1, List.append_nil]; rfl, by rwa [List.append_nil], ?_, ?_,
        fun _ _ _ => rfl⟩
      · intro c hc; rw [eq1, List.append_nil]; exact cl c hc
      · intro c hc; rw [eq1, List.append_nil]; exact cr c hc

theorem nextP_logs (env : Env τ T D node A0) (fed : Fed τ g T) :
    ∀ S : Shape, WF S → S.nodes.Nodup → Logs τ T D node A0 g S (nextP T S)
  | .tip c, wf, _ => by
    intro st L hI hlt gd cnt
    cases st with
    | join _ _ _ _ _ => exact hI.elim
    | tip es =>
      change es.length < 5 at hlt
      have c0 : cntL D node c L = es.length := by
        rw [cnt c (List.mem_singleton_self c)]; simp [ent]
      have hs : Slot c (cntL D node c L) := ⟨by have := wf.1; omega, wf.2,
        by rw [c0, capAt_tip wf.1]; exact hlt⟩
      have fr := fresh env gd hs
      have hs0 := hs
      rw [c0] at fr hs0
      obtain ⟨-, g2, g3⟩ := nextP_grows g T fed env.rich (.tip c) wf (.tip es) hI hlt
      refine ⟨[Q τ T c es.length], ?_, ?_, ?_, ?_⟩
      · simp only [nextP, if_pos hlt, tipP, hist_bind, hist_hQuery, hist_pure]
        rw [← Q_tip T wf.1, if_neg fr, List.append_assoc]
      · have := good_snoc gd hs
        rwa [c0] at this
      · intro c' hc'
        rw [List.mem_singleton.mp hc', cntL_append, c0, cntL_slot env hs0, if_pos rfl]
        have := ent_self g2 (by simp [Shape.nodes])
        simp only [idx] at this
        rw [this, g3]
        rfl
      · intro c' hc'
        rw [cntL_slot env hs0, if_neg (fun e => hc' (by simp [Shape.nodes, e]))]
  | .join j tl tr, wf, nd => by
    have wf' := wf
    obtain ⟨h1, h2, il, ir, wl, wr⟩ := wf
    simp only [Shape.nodes, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at nd
    obtain ⟨⟨jl, jr⟩, ndl, ndr, dis'⟩ := nd
    have dis : ∀ c ∈ tl.nodes, c ∉ tr.nodes := fun c hc hc' => dis' c hc c hc' rfl
    have gl := nextP_grows g T fed env.rich tl wl
    have gr := nextP_grows g T fed env.rich tr wr
    have ll := nextP_logs env fed tl wl ndl
    have lr := nextP_logs env fed tr wr ndr
    intro st L hI hlt gd cnt
    cases st with
    | tip _ => exact hI.elim
    | join es l r s q =>
      have hI' := hI
      obtain ⟨il', ir', xll, xlr, hs', e, hv, hc, hmin⟩ := hI
      change es.length < capAt j at hlt
      have capl : tl.cap = capAt (2 * j) := by rw [cap_wf wl, il]
      have capr : tr.cap = capAt (2 * j + 1) := by rw [cap_wf wr, ir]
      -- counts below and at `j`
      have cl : ∀ c ∈ tl.nodes, cntL D node c L = ent tl l c := fun c hc => by
        rw [cnt c (by simp [Shape.nodes, hc])]
        simp only [ent]
        rw [if_neg (show c ≠ j from fun h => jl (h ▸ hc)), ent_out r (dis c hc)]; omega
      have cr : ∀ c ∈ tr.nodes, cntL D node c L = ent tr r c := fun c hc => by
        rw [cnt c (by simp [Shape.nodes, hc])]
        simp only [ent]
        rw [if_neg (show c ≠ j from fun h => jr (h ▸ hc)), ent_out l (fun h => dis c h hc)]; omega
      have cj : cntL D node j L = es.length := by
        rw [cnt j (by simp [Shape.nodes])]
        simp [ent, ent_out l jl, ent_out r jr]
      have rich1 : (es.map fun e => (e.li, e.ri)).length <
          (found τ j (capAt (2 * j) + capAt (2 * j + 1))).length := by
        rw [List.length_map]; have := env.rich j h1 h2; omega
      have spec := fillP_spec g j h1 h2 tl tr wl wr il ir (nextP T tl) (nextP T tr) gl gr
        (es.map fun e => (e.li, e.ri)) rich1
        (tl.cap + tr.cap) ⟨l, r, s, q⟩ ⟨il', ir', xll, xlr, hs', e⟩ (by rw [capl, capr]; omega)
      obtain ⟨L1, k1, k2, k3, k4, k5⟩ := fillP_logs g j h1 h2 tl tr wl wr il ir (nextP T tl)
        (nextP T tr) gl gr ll lr dis (es.map fun e => (e.li, e.ri)) rich1
        (tl.cap + tr.cap) ⟨l, r, s, q⟩ L ⟨il', ir', xll, xlr, hs', e⟩ (by rw [capl, capr]; omega)
        gd cl cr
      have cj1 : cntL D node j (L ++ L1) = es.length := by
        rw [cntL_append, cj, k5 j jl jr]
        rfl
      have hsj : Slot j (cntL D node j (L ++ L1)) := ⟨h1, by omega, by rw [cj1]; exact hlt⟩
      have fr := fresh env k2 hsj
      have hsj0 := hsj
      rw [cj1] at fr hsj0
      have gs := nextP_grows g T fed env.rich (.join j tl tr) wf' (.join es l r s q) hI' hlt
      simp only [nextP, if_pos hlt, hist_bind, evalWithAnswerFn_bind] at gs ⊢
      rw [k1]
      generalize hy : evalWithAnswerFn g (fillP j (nextP T tl) (nextP T tr) (tl.cap + tr.cap)
        ⟨l, r, s, q⟩) = y at spec k3 k4 gs ⊢
      obtain ⟨y1, ⟨yl, yr, yll, ylr, ys, ye⟩, yq, -, -⟩ := spec
      obtain ⟨b, z⟩ := y
      simp only at y1 yl yr yll ylr ys ye yq k3 k4 gs ⊢
      subst y1
      obtain ⟨zl, zr, zs, zq⟩ := z
      simp only at yl yr yll ylr ys ye yq k3 k4 gs ⊢
      cases zq with
      | nil => exact absurd rfl yq
      | cons p q' =>
        have pf : found τ j zs = (es.map fun e => (e.li, e.ri)) ++ p :: q' := ye.symm
        have pk : (found τ j (capAt (2 * j) + capAt (2 * j + 1))).getD es.length (0, 0) = p := by
          rw [prefix_getD (found_prefix j ys) (by rw [pf]; simp)]
          rw [pf, List.getD_append_right _ _ _ _ (by simp), List.length_map, Nat.sub_self]
          rfl
        have pb := found_bounds j zs p (by rw [pf]; simp)
        have al : zl.at' p.1 = E τ (2 * j) p.1 := by
          have := inv_vals yl; rw [il] at this
          exact vals_at this (by omega)
        have ar : zr.at' p.2 = E τ (2 * j + 1) p.2 := by
          have := inv_vals yr; rw [ir] at this
          exact vals_at this (by omega)
        have hq : joinQuery j (zl.at' p.1) (zr.at' p.2) = Q τ T j es.length := by
          rw [Q_join T h2, pk, al, ar]
        simp only [askP, hist_bind, hist_hQuery, hist_pure, evalWithAnswerFn_bind,
          evalWithAnswerFn_pure] at gs ⊢
        rw [← List.append_assoc] at fr
        rw [hq, if_neg fr]
        refine ⟨L1 ++ [Q τ T j es.length], by simp only [List.append_assoc], ?_, ?_, ?_⟩
        · have := good_snoc k2 hsj
          rw [cj1] at this
          simpa only [List.append_assoc] using this
        · intro c hc
          rw [← List.append_assoc, cntL_append, cntL_slot env hsj0]
          simp only [ent]
          simp only [Shape.nodes, List.mem_cons, List.mem_append] at hc
          rcases hc with rfl | hc | hc
          · rw [if_pos rfl, if_pos rfl, cj1, ent_out zl jl, ent_out zr jr, List.length_append,
              List.length_singleton]
          · have hcj : c ≠ j := fun h => jl (h ▸ hc)
            rw [if_neg hcj, if_neg hcj, k3 c hc, ent_out zr (dis c hc)]; omega
          · have hcj : c ≠ j := fun h => jr (h ▸ hc)
            rw [if_neg hcj, if_neg hcj, k4 c hc, ent_out zl (fun h => dis c h hc)]; omega
        · intro c hc
          simp only [Shape.nodes, List.mem_cons, List.mem_append, not_or] at hc
          rw [cntL_append, cntL_slot env hsj0, if_neg hc.1, k5 c hc.2.1 hc.2.2]

end Steps

/-! ### The first pass under the real hash -/

section Main
variable {τ : Nat → Nat → BitVec 256} {T : List (Node × Node × Node)} {D : Finset Query}
  {node : Query → Option Nat} {A0 : List Query}

variable (τ T) in
open Classical in
/-- The hash answering every slot query by the tape and every other query by `h`. -/
noncomputable def patch (h : Hash) : Hash := fun q =>
  if hq : ∃ p : Nat × Nat, Slot p.1 p.2 ∧ Q τ T p.1 p.2 = q then
    τ (Classical.choose hq).1 (Classical.choose hq).2
  else h q

theorem fed_patch (rich : Rich τ) (nt : NoTwins τ) (h : Hash) : Fed τ (patch τ T h) T := by
  intro c k c1 c2 ck
  have hs : Slot c k := ⟨c1, c2, ck⟩
  have hq : ∃ p : Nat × Nat, Slot p.1 p.2 ∧ Q τ T p.1 p.2 = Q τ T c k := ⟨(c, k), hs, rfl⟩
  unfold patch
  rw [dif_pos hq]
  obtain ⟨ps, pe⟩ := Classical.choose_spec hq
  have ec : (Classical.choose hq).1 = c := by
    have := Q_node (τ := τ) T ps
    rw [pe, Q_node (τ := τ) T hs] at this
    exact (Option.some.inj this).symm
  rw [ec] at ps pe ⊢
  rw [Q_inj T rich nt ps hs pe]

theorem patch_off (h : Hash) {q : Query} (hq : ¬ ∃ p : Nat × Nat, Slot p.1 p.2 ∧ Q τ T p.1 p.2 = q) :
    patch τ T h q = h q := by
  unfold patch; rw [dif_neg hq]

theorem ent_init : ∀ (S : Shape) (c : Nat), ent S (St.init S) c = 0
  | .tip _, c => by simp [ent, St.init]
  | .join _ l r, c => by
    show (if c = _ then ([] : List Ent).length else 0) + ent l (St.init l) c + ent r (St.init r) c = 0
    rw [ent_init l, ent_init r]; simp

/-- The log of the first pass, on two subshapes of the root. -/
theorem pass_log (env : Env τ T D node A0) (g : Hash) (fed : Fed τ g T) {S1 S2 : Shape}
    (w1 : WF S1) (i1 : idx S1 = 2) (w2 : WF S2) (i2 : idx S2 = 3)
    (nd : (S1.nodes ++ S2.nodes).Nodup) :
    ∃ L, hist g (passCalls T S1 S2) A0 = A0 ++ L ∧ Good τ T D node L := by
  rw [List.nodup_append] at nd
  obtain ⟨nd1, nd2, dis'⟩ := nd
  have cap1 : S1.cap = capAt (2 * 1) := by rw [cap_wf w1, i1]
  have cap2 : S2.cap = capAt (2 * 1 + 1) := by rw [cap_wf w2, i2]
  have r1 := env.rich 1 le_rfl (by norm_num)
  rw [capAt_one] at r1
  obtain ⟨L, k1, k2, -, -, -⟩ := fillP_logs g 1 le_rfl (by norm_num) S1 S2 w1 w2 i1 i2
    (nextP T S1) (nextP T S2) (nextP_grows g T fed env.rich _ w1) (nextP_grows g T fed env.rich _ w2)
    (nextP_logs g env fed S1 w1 nd1) (nextP_logs g env fed S2 w2 nd2)
    (fun c hc hc' => dis' c hc c hc' rfl) [] (by rw [List.length_nil]; omega)
    (S1.cap + S2.cap) ⟨St.init S1, St.init S2, 0, []⟩ []
    ⟨inv_init _, inv_init _, by rw [init_es]; simp, by rw [init_es]; simp, Nat.zero_le _, rfl⟩
    (by rw [cap1, cap2]; exact Nat.le_add_left _ _)
    (fun i hi => absurd hi (Nat.not_lt_zero _))
    (fun c _ => (ent_init S1 c).symm) (fun c _ => (ent_init S2 c).symm)
  refine ⟨L, ?_, by simpa using k2⟩
  unfold passCalls
  rw [hist_bind, hist_pure, List.append_nil] at *
  simpa using k1

/-- The first pass under a hash that answers each fresh slot query by the tape (as the swap of
`HashSwap` does) picks, and makes exactly the experiment's `reads` calls. -/
theorem firstPass_swap (env : Env τ T D node A0) (h : Hash)
    (fedSlot : ∀ X q B, hist h (firstPass T) A0 = X ++ q :: B → q ∈ D → ∀ c, node q = some c →
      cntL D node c X < capAt c → h q = τ c (cntL D node c X))
    (a : Uniform2752.Top.Allowance.experiment.Ω)
    (lab : LabTape τ 1 Uniform2752.Top.Allowance.tree (Uniform2752.Top.Allowance.experiment.tape a)) :
    (∃ u v, evalWithAnswerFn h (firstPass T) = .picked u v) ∧
      calls h (firstPass T) = Uniform2752.Top.Allowance.reads a := by
  have fg := fed_patch (T := T) env.rich env.nt h
  obtain ⟨⟨w1, i1⟩, ⟨w2, i2⟩⟩ := root_wf
  obtain ⟨L, hL, gd⟩ := pass_log env (patch τ T h) fg w1 i1 w2 i2 root_nodes.1
  rw [← firstPass_eq] at hL
  have ag := agree_run (patch τ T h) h (firstPass T) A0
    (fun q hq => by
      rw [patch_off h]
      rintro ⟨p, ps, rfl⟩
      exact env.off _ hq p.1 ⟨env.inDQ _ _ ps, env.nodeQ _ _ ps⟩)
    (fun L1 q L2 L2' e1 e2 => by
      rw [hL, List.append_assoc] at e1
      have eL := List.append_cancel_left e1
      have hi : L1.length < L.length := by rw [eL]; simp
      obtain ⟨c, hs, eq⟩ := gd L1.length hi
      have tk : L.take L1.length = L1 := by rw [eL]; exact List.take_left' rfl
      have gt : L[L1.length] = q := by simp [eL]
      rw [tk] at hs eq
      rw [gt] at eq
      rw [eq] at e2 ⊢
      have := fedSlot (A0 ++ L1) _ L2' (by rw [e2, List.append_assoc]) (env.inDQ _ _ hs) c
        (env.nodeQ _ _ hs) (by rw [cntL_append, cntL_off env, Nat.zero_add]; exact hs.2.2)
      rw [cntL_append, cntL_off env, Nat.zero_add] at this
      rw [this]
      exact (fg c _ hs.1 hs.2.1 hs.2.2).symm)
  obtain ⟨-, ev, cl⟩ := ag
  obtain ⟨pk, cc⟩ := firstPass_reads (patch τ T h) T fg env.rich env.nt a lab
  exact ⟨by rw [ev]; exact pk, by rw [cl]; exact cc⟩

end Main

end Alias29.U2752.Top.Tape
