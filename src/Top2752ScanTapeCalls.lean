import Top2752ScanTape
import TopAllowanceTree

/-!
# Hash calls of the 2,752 HT3 first pass on a tape

Status: proves that on a fed tape the first pass picks and makes exactly the experiment's
`reads` hash calls; not shown: the tape from the sample space (`Fed`, `Rich`, `NoTwins`,
`LabTape` are inputs), the recovery pass, or blocks per call.

Statement. With `τ`, `E`, `found`, `Fed`, `Rich` and `Inv` of `Top2752ScanTape`, two more inputs:
* `NoTwins τ`: the first `capAt c` entry values of each node `1 ≤ c < 824` are distinct.
* `LabTape τ 1 p x`: every list of the `TreeCost` tape `x` holds the low 120 bits of the tape
  entries modulo the join's modulus (`Labels`).

Results:
* `found_length`: under `Labels`, `(found τ j s).length = Pair.cntP s f g`.
* `size_calls`: a node with `t` entries holds `t + TreeCost.calls p t x` entries in its subtree.
* `firstPass_reads`: with no twins, `firstPass T` picks a pair, and
  `calls h (firstPass T) = Allowance.reads a` when `LabTape τ 1 tree (experiment.tape a)`.
-/

namespace Alias29.U2752.Top.Tape
open ShrincsGolf OracleComp
open Alias29.Images.FieldTree (Node merkleNodeOf)
open Alias29.U2752.Top
set_option autoImplicit false

variable {τ : Nat → Nat → BitVec 256}

/-! ### Pair counts -/

section Count
open Finset
open ShrincsGolfCandidate.Match (Pair.cntP)

variable (τ) in
def agreeE (j a b : Nat) : Bool := agree j (E τ (2 * j) a) (E τ (2 * j + 1) b)

theorem card_range_filter (P : Nat → Bool) (k : Nat) :
    #{i ∈ range k | P i = true} = ((List.range k).filter P).length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Finset.range_add_one, filter_insert, List.range_succ, List.filter_append, List.length_append]
    by_cases hp : P k = true
    · rw [if_pos hp, card_insert_of_notMem (by simp), ih]
      simp [hp]
    · rw [if_neg hp, ih]
      simp [hp]

theorem newP_even (j s : Nat) (ev : s % 2 = 0) (hs : s / 2 < capAt (2 * j))
    (hr : s / 2 ≤ capAt (2 * j + 1)) :
    (newP j (full τ (2 * j)) (full τ (2 * j + 1)) s).length =
      ((List.range (s / 2)).filter fun i => agreeE τ j (s / 2) i).length := by
  unfold newP
  rw [if_pos ev, full_get? hs]
  simp only [List.length_map]
  rw [show min (s / 2) (full τ (2 * j + 1)).length = s / 2 by rw [full_length]; omega]
  congr 1
  apply List.filter_congr
  intro i hi
  rw [List.mem_range] at hi
  rw [full_get (by omega)]
  rfl

theorem newP_odd (j s : Nat) (ev : ¬ s % 2 = 0) (hs : s / 2 < capAt (2 * j + 1))
    (hl : s / 2 + 1 ≤ capAt (2 * j)) :
    (newP j (full τ (2 * j)) (full τ (2 * j + 1)) s).length =
      ((List.range (s / 2 + 1)).filter fun i => agreeE τ j i (s / 2)).length := by
  unfold newP
  rw [if_neg ev, full_get? hs]
  simp only [List.length_map]
  rw [show min (s / 2 + 1) (full τ (2 * j)).length = s / 2 + 1 by rw [full_length]; omega]
  congr 1
  apply List.filter_congr
  intro i hi
  rw [List.mem_range] at hi
  rw [full_get (by omega)]
  rfl

variable {n n' m : Nat} (j : Nat) (f : Fin n → Fin m) (g : Fin n' → Fin m)

variable (τ) in
/-- The labels of the lists at join `j` are the reduced low fields of the tape entries. -/
def Labels : Prop :=
  m = modulus j ∧ n = capAt (2 * j) ∧ n' = capAt (2 * j + 1) ∧
    (∀ a : Fin n, (f a).val = (E τ (2 * j) a).toNat % 2^120 % m) ∧
    (∀ b : Fin n', (g b).val = (E τ (2 * j + 1) b).toNat % 2^120 % m)

variable {j f g}

theorem labels_agree (hL : Labels τ j f g) (a : Fin n) (b : Fin n') :
    f a = g b ↔ agreeE τ j a b = true := by
  obtain ⟨hm, -, -, hf, hg⟩ := hL
  unfold agreeE agree
  rw [Fin.ext_iff, hf, hg, ← hm, beq_iff_eq]

/-- The pairs found by `s` reads are the equal label pairs of the first `s` entries. -/
theorem found_length (hL : Labels τ j f g) (eq : n' = n) :
    ∀ s ≤ n + n', (found τ j s).length = Pair.cntP s f g := by
  have hn := hL.2.1
  have hn' := hL.2.2.1
  intro s
  induction s with
  | zero =>
    intro _
    rw [found_zero, Pair.cntP]
    show 0 = _
    symm
    rw [card_eq_zero, filter_eq_empty_iff]
    intro p _ hp
    omega
  | succ s ih =>
    intro hs
    rw [found_succ, List.length_append, ih (by omega)]
    -- split the new count
    have split : Pair.cntP (s + 1) f g = Pair.cntP s f g +
        #{p : Fin n × Fin n' | (if s % 2 = 0 then p.1.1 = s / 2 ∧ p.2.1 < s / 2
          else p.2.1 = s / 2 ∧ p.1.1 < s / 2 + 1) ∧ f p.1 = g p.2} := by
      unfold Pair.cntP
      rw [← card_union_of_disjoint]
      · congr 1
        ext p
        simp only [mem_filter, mem_univ, true_and, mem_union]
        split_ifs with ev <;> omega
      · rw [disjoint_filter]
        intro p _ h1 h2
        split_ifs at h2 with ev <;> omega
    rw [split]
    congr 1
    by_cases ev : s % 2 = 0
    · rw [newP_even j s ev (by omega) (by omega), ← card_range_filter]
      simp only [if_pos ev]
      symm
      refine card_bij (fun p _ => p.2.1) ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp
        rw [mem_filter, mem_range]
        refine ⟨hp.1.2, ?_⟩
        rw [← hp.1.1]
        exact (labels_agree hL p.1 p.2).mp hp.2
      · intro p hp q hq e
        simp only [mem_filter, mem_univ, true_and] at hp hq
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext e)
      · intro i hi
        rw [mem_filter, mem_range] at hi
        refine ⟨(⟨s / 2, by omega⟩, ⟨i, by omega⟩), ?_, rfl⟩
        rw [mem_filter]
        exact ⟨mem_univ _, ⟨rfl, hi.1⟩, (labels_agree hL _ _).mpr hi.2⟩
    · rw [newP_odd j s ev (by omega) (by omega), ← card_range_filter]
      simp only [if_neg ev]
      symm
      refine card_bij (fun p _ => p.1.1) ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp
        rw [mem_filter, mem_range]
        refine ⟨hp.1.2, ?_⟩
        rw [← hp.1.1]
        exact (labels_agree hL p.1 p.2).mp hp.2
      · intro p hp q hq e
        simp only [mem_filter, mem_univ, true_and] at hp hq
        exact Prod.ext (Fin.ext e) (Fin.ext (by omega))
      · intro i hi
        rw [mem_filter, mem_range] at hi
        refine ⟨(⟨i, by omega⟩, ⟨s / 2, by omega⟩), ?_, rfl⟩
        rw [mem_filter]
        exact ⟨mem_univ _, ⟨rfl, hi.1⟩, (labels_agree hL _ _).mpr hi.2⟩

end Count

/-! ### Entries and `TreeCost.calls` -/

section Cost
open ShrincsGolfCandidate.Match (Pair.cntP Pair.used Pair.lt_used Pair.cntP_mono)
open Uniform2752.Top.Allowance (matchesHeap)

abbrev TS := Uniform2752.Trees.Shape

variable (τ) in
/-- Every list of a `TreeCost` tape holds the labels of the tape entries. -/
def LabTape : (j : Nat) → (p : TS) → Uniform2752.TreeCost.Tape p → Prop
  | _, .leaf _, _ => True
  | j, .join _ _ _ a b, x => Labels τ j x.1.1 x.1.2 ∧ LabTape (2 * j) a x.2.1 ∧ LabTape (2 * j + 1) b x.2.2

theorem used_eq {N T s : Nat} {R : Type} [Fintype R] [DecidableEq R]
    (x : (Fin ((N + 1) / 2) → R) × (Fin (N / 2) → R)) (hs : s ≤ N)
    (hup : s = N ∨ T ≤ Pair.cntP s x.1 x.2) (hlo : s = 0 ∨ Pair.cntP (s - 1) x.1 x.2 < T) :
    Pair.used N T x = s := by
  apply le_antisymm
  · by_contra hlt
    have := (Pair.lt_used x).mp (show s < Pair.used N T x by omega)
    omega
  · rcases hlo with h0 | h0
    · omega
    · rcases Nat.eq_zero_or_pos s with z | z
      · omega
      · have := (Pair.lt_used x).mpr ⟨by omega, h0⟩
        omega

theorem tip_of_wf {c : Nat} (hc : 412 ≤ c) : ∀ {S : Shape}, WF S → idx S = c → ∃ c', S = .tip c'
  | .tip c', _, _ => ⟨c', rfl⟩
  | .join _ _ _, w, e => by simp only [WF, idx] at w e; omega

theorem join_of_wf {c : Nat} (hc : c < 412) : ∀ {S : Shape}, WF S → idx S = c →
    ∃ tl tr, S = .join c tl tr
  | .tip _, w, e => by simp only [WF, idx] at w e; omega
  | .join c' tl tr, _, e => ⟨tl, tr, by simp only [idx] at e; rw [e]⟩

/-- On the tape, a node's entries plus the experiment's calls below it count all its entries. -/
theorem size_calls : ∀ (p : TS) (j : Nat) (S : Shape) (st : St) (x : Uniform2752.TreeCost.Tape p),
    matchesHeap j p = true → WF S → idx S = j → Inv τ S st → LabTape τ j p x →
    st.size = st.es.length + Uniform2752.TreeCost.calls p st.es.length x
  | .leaf _, j, S, st, x, hp, wS, iS, hI, _ => by
    have hj : 412 ≤ j := by simp only [matchesHeap, decide_eq_true_eq] at hp; omega
    obtain ⟨c, rfl⟩ := tip_of_wf hj wS iS
    cases st with
    | join _ _ _ _ _ => exact hI.elim
    | tip es => simp [St.size, St.es, Uniform2752.TreeCost.calls]
  | .join m n t a b, j, S, st, (x1, x2, x3), hp, wS, iS, hI, hx => by
    simp only [matchesHeap, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨⟨hj, hm, hn, ht⟩, ha⟩, hb⟩ := hp
    obtain ⟨tl, tr, rfl⟩ := join_of_wf hj wS iS
    obtain ⟨h1, -, il, ir, wl, wr⟩ := wS
    cases st with
    | tip _ => exact hI.elim
    | join es l r s q =>
      obtain ⟨il', ir', ll, lr, hs, e, -, -, hmin⟩ := hI
      obtain ⟨hL, xa, xb⟩ := hx
      simp only at hL xa xb
      have hn1 := hL.2.1
      have hn2 := hL.2.2.1
      have fl := found_length hL (by omega)
      have hu : Pair.used (n + n) es.length x1 = s := by
        refine used_eq x1 (by omega) ?_ ?_
        · right
          rw [← fl s (by omega), ← e, List.length_append, List.length_map]
          omega
        · rcases hmin with h0 | h0
          · exact Or.inl h0
          · right; rw [← fl (s - 1) (by omega)]; exact h0
      have sa := size_calls a (2 * j) tl l x2 ha wl il il' xa
      have sb := size_calls b (2 * j + 1) tr r x3 hb wr ir ir' xb
      rw [ll] at sa
      rw [lr] at sb
      show es.length + l.size + r.size =
        es.length + Uniform2752.TreeCost.calls (.join m n t a b) es.length (x1, x2, x3)
      simp only [Uniform2752.TreeCost.calls, hu]
      omega

end Cost

/-! ### The first pass -/

section Pass
open Alias29.Contest (calls calls_bind calls_pure)
open ShrincsGolfCandidate.Match (Pair.cntP Pair.used)
open Uniform2752.Top.Allowance (matchesHeap)

variable (h : Hash) (T : List (Node × Node × Node))

theorem shape_wf : ∀ (f j : Nat), 1 ≤ j → j < 824 → (j < 412 → 412 ≤ j * 2 ^ f) →
    WF (shape f j) ∧ idx (shape f j) = j
  | 0, j, _, h2, hb => by
    have : 412 ≤ j := by
      rcases Nat.lt_or_ge j 412 with lt | ge
      · have := hb lt; simpa using this
      · exact ge
    exact ⟨⟨this, h2⟩, rfl⟩
  | f + 1, j, h1, h2, hb => by
    unfold shape
    split_ifs with hj
    · have e : 2 * j * 2 ^ f = j * 2 ^ (f + 1) := by rw [pow_succ]; ring
      have e' : (2 * j + 1) * 2 ^ f ≥ 2 * j * 2 ^ f := Nat.mul_le_mul_right _ (by omega)
      have hb' := hb hj
      obtain ⟨wl, il⟩ := shape_wf f (2 * j) (by omega) (by omega) (fun _ => by omega)
      obtain ⟨wr, ir⟩ := shape_wf f (2 * j + 1) (by omega) (by omega) (fun _ => by omega)
      exact ⟨⟨h1, hj, il, ir, wl, wr⟩, rfl⟩
    · exact ⟨⟨by omega, h2⟩, rfl⟩

theorem root_wf : (WF rootShapes.1 ∧ idx rootShapes.1 = 2) ∧ (WF rootShapes.2 ∧ idx rootShapes.2 = 3) :=
  ⟨shape_wf 9 2 (by norm_num) (by norm_num) (fun _ => by norm_num),
    shape_wf 9 3 (by norm_num) (by norm_num) (fun _ => by norm_num)⟩

variable (τ) in
/-- No two entries of one node have the same value. -/
def NoTwins : Prop :=
  ∀ c, 1 ≤ c → c < 824 → ∀ a b, a < capAt c → b < capAt c → E τ c a = E τ c b → a = b

theorem map_vals {c : Nat} {es : List Ent} (h : Vals τ c es) :
    es.map Ent.v = (List.range es.length).map (E τ c) := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range]
  have := h k (by simpa using h1)
  rwa [List.getD_eq_getElem _ _ (by simpa using h1)] at this

theorem nodup_vals (nt : NoTwins τ) {c : Nat} (c1 : 1 ≤ c) (c2 : c < 824) {es : List Ent}
    (h : Vals τ c es) (hl : es.length ≤ capAt c) : (es.map Ent.v).Nodup := by
  rw [map_vals h]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro a ha b hb e
  rw [List.mem_range] at ha hb
  exact nt c c1 c2 a b (by omega) (by omega) e

theorem twins_false (nt : NoTwins τ) : ∀ {S : Shape} {st : St}, WF S → Inv τ S st → st.twins = false
  | .tip c, .tip es, w, hI => by
    have := nodup_vals nt (by have := w.1; omega) w.2 hI.2 (by rw [capAt_tip w.1]; exact hI.1)
    simp [St.twins, this]
  | .join j tl tr, .join es l r s q, w, hI => by
    obtain ⟨w1, w2, -, -, wl, wr⟩ := w
    have := nodup_vals nt w1 (by omega) hI.2.2.2.2.2.2.1 hI.2.2.2.2.2.2.2.1
    simp [St.twins, this, twins_false nt wl hI.1, twins_false nt wr hI.2.1]
  | .tip _, .join _ _ _ _ _, _, hI => hI.elim
  | .join _ _ _, .tip _, _, hI => hI.elim

theorem capAt_one : capAt 1 = 1 := by decide

/-- The first pass on any two subshapes of the root (`passCalls`), on a fed tape. -/
theorem pass_tape' (fed : Fed τ h T) (rich : Rich τ) (nt : NoTwins τ) {S1 S2 : Shape}
    (w1 : WF S1) (i1 : idx S1 = 2) (w2 : WF S2) (i2 : idx S2 = 3) {m n t : Nat} {a b : TS}
    (hp : matchesHeap 1 (.join m n t a b) = true) :
    ∀ x : Uniform2752.TreeCost.Tape (.join m n t a b), LabTape τ 1 (.join m n t a b) x →
    (∃ u v, evalWithAnswerFn h (passCalls T S1 S2) = .picked u v) ∧
      calls h (passCalls T S1 S2) = Uniform2752.TreeCost.calls (.join m n t a b) 1 x
  | (x1, x2, x3), lab => by
    simp only [matchesHeap, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨-, ha⟩, hb⟩ := hp
    obtain ⟨hL, xa, xb⟩ := lab
    simp only at hL xa xb
    have fl := found_length hL (by have := hL.2.1; have := hL.2.2.1; omega)
    have hn1 := hL.2.1
    have hn2 := hL.2.2.1
    have cap1 : S1.cap = capAt (2 * 1) := by rw [cap_wf w1, i1]
    have cap2 : S2.cap = capAt (2 * 1 + 1) := by rw [cap_wf w2, i2]
    have r1 := rich 1 le_rfl (by norm_num)
    rw [capAt_one] at r1
    have spec := fillP_spec h 1 le_rfl (by norm_num) S1 S2 w1 w2 i1 i2
      (nextP T S1) (nextP T S2)
      (nextP_grows h T fed rich _ w1) (nextP_grows h T fed rich _ w2) [] (by
        rw [List.length_nil]; omega)
      (S1.cap + S2.cap) ⟨St.init S1, St.init S2, 0, []⟩
      ⟨inv_init _, inv_init _, by rw [init_es]; simp, by rw [init_es]; simp, Nat.zero_le _, rfl⟩
      (by rw [cap1, cap2]; exact Nat.le_add_left _ _)
    obtain ⟨c1, k1, k2⟩ := fillP_calls h 1 S1 S2 (nextP T S1)
      (nextP T S2) (nextP_calls h T _) (nextP_calls h T _)
      (S1.cap + S2.cap) ⟨St.init S1, St.init S2, 0, []⟩
      (init_capped _) (init_capped _)
    have z1 := init_size S1
    have z2 := init_size S2
    generalize hy : evalWithAnswerFn h (fillP 1 (nextP T S1) (nextP T S2)
      (S1.cap + S2.cap) ⟨St.init S1, St.init S2, 0, []⟩) = y at spec c1
    obtain ⟨-, ⟨yl, yr, yll, ylr, ys, ye⟩, yq, -, ynew⟩ := spec
    obtain ⟨ylt, ymin⟩ := ynew rfl
    rw [List.nil_append] at ye
    have hu : Pair.used (n + n) 1 x1 = y.2.s := by
      refine used_eq x1 (by omega) ?_ ?_
      · right
        rw [← fl y.2.s (by omega), ← ye]
        cases hq : y.2.q with
        | nil => exact absurd hq yq
        | cons _ _ => simp
      · right
        rw [← fl (y.2.s - 1) (by omega)]
        simp only [List.length_nil] at ymin
        omega
    have sa := size_calls a 2 S1 y.2.l x2 ha w1 i1 yl xa
    have sb := size_calls b 3 S2 y.2.r x3 hb w2 i2 yr xb
    rw [yll] at sa
    rw [ylr] at sb
    constructor
    · unfold passCalls
      rw [evalWithAnswerFn_bind, hy, evalWithAnswerFn_pure]
      unfold decide1
      cases hq : y.2.q with
      | nil => exact absurd hq yq
      | cons p _ =>
        simp only [twins_false nt w1 yl, twins_false nt w2 yr, Bool.or_false, Bool.false_eq_true,
          if_false]
        exact ⟨_, _, rfl⟩
    · unfold passCalls
      rw [calls_bind, calls_pure]
      show _ = Pair.used (n + n) 1 x1 + _ + _
      rw [hu]
      have e1 : (⟨St.init S1, St.init S2, 0, []⟩ : Half).l.size = 0 := z1
      have e2 : (⟨St.init S1, St.init S2, 0, []⟩ : Half).r.size = 0 := z2
      show _ = y.2.s + Uniform2752.TreeCost.calls a ((y.2.s + 1) / 2) x2 +
        Uniform2752.TreeCost.calls b (y.2.s / 2) x3
      omega

theorem firstPass_eq : firstPass T = passCalls T rootShapes.1 rootShapes.2 := rfl

/-- On a fed tape with enough pairs at every join and no repeated value, the first pass picks a
pair, and its hash calls are the experiment's `TreeCost.calls` at the root. -/
theorem pass_tape (fed : Fed τ h T) (rich : Rich τ) (nt : NoTwins τ) {m n t : Nat} {a b : TS}
    (hp : matchesHeap 1 (.join m n t a b) = true) (x : Uniform2752.TreeCost.Tape (.join m n t a b))
    (lab : LabTape τ 1 (.join m n t a b) x) :
    (∃ u v, evalWithAnswerFn h (firstPass T) = .picked u v) ∧
      calls h (firstPass T) = Uniform2752.TreeCost.calls (.join m n t a b) 1 x := by
  rw [firstPass_eq]
  exact pass_tape' h T fed rich nt root_wf.1.1 root_wf.1.2 root_wf.2.1 root_wf.2.2 hp x lab

/-- The same at the experiment's tree: the first pass makes `reads a` hash calls. -/
theorem firstPass_reads (fed : Fed τ h T) (rich : Rich τ) (nt : NoTwins τ)
    (a : Uniform2752.Top.Allowance.experiment.Ω)
    (lab : LabTape τ 1 Uniform2752.Top.Allowance.tree (Uniform2752.Top.Allowance.experiment.tape a)) :
    (∃ u v, evalWithAnswerFn h (firstPass T) = .picked u v) ∧
      calls h (firstPass T) = Uniform2752.Top.Allowance.reads a :=
  pass_tape h T fed rich nt Uniform2752.Top.Allowance.schedule.1 _ lab

end Pass

end Alias29.U2752.Top.Tape
