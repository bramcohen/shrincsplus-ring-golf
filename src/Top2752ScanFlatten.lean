import Top2752ScanFirst
import Top2752ScanMoreB

/-!
# From the first-pass subtrees to the recovery heap

`Descending m A H j` keeps the original heap `A` as a snapshot. At every pending frame
`2..j`, `H` still agrees with `A` and memory represents its first-pass list and cursor.
At a finished frame the old list is a prefix of the *complete* part `es.take done`.
It need not be a prefix of the filtered output, whose entries are selected by `use`.

* `passAt.descending` starts this invariant on exactly the two flattenings in `recover`.
* `Descending.tip` supplies the list premise of `tip_batch`.
* `Descending.join` recovers the parent node and `CursorB` over the two complete child
  prefixes. Extending the children preserves the saved draw and its queue.

This concerns the list and cursor words. Registers, output pointers, the representation of
finished frames in memory and the execution of the join still require separate proofs.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

/-! ### A draw survives extension of both child lists -/

private theorem getD_prefix {X X' : List Ent} (h : X <+: X') {i : Nat} (hi : i < X.length) :
    X'.getD i default = X.getD i default := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (lt_of_lt_of_le hi h.length_le)]
  exact (h.getElem hi).symm

theorem newP_extend {j t : Nat} {X Y X' Y' : List Ent}
    (lx : X.length = (t + 2) / 2) (ly : Y.length = (t + 1) / 2)
    (px : X <+: X') (py : Y <+: Y') : newP j X' Y' t = newP j X Y t := by
  have ex := px.length_le
  have ey := py.length_le
  unfold newP
  by_cases ht : t % 2 = 0
  · have h : t / 2 < X.length := by omega
    rw [if_pos ht, if_pos ht, List.getElem?_eq_getElem h,
      List.getElem?_eq_getElem (lt_of_lt_of_le h ex), px.getElem h]
    dsimp only
    rw [min_eq_left (by omega : t / 2 ≤ Y'.length), min_eq_left (by omega : t / 2 ≤ Y.length)]
    congr 1
    apply List.filter_congr
    intro i hi
    rw [List.mem_range] at hi
    rw [getD_prefix py (by omega : i < Y.length)]
  · have h : t / 2 < Y.length := by omega
    rw [if_neg ht, if_neg ht, List.getElem?_eq_getElem h,
      List.getElem?_eq_getElem (lt_of_lt_of_le h ey), py.getElem h]
    dsimp only
    rw [min_eq_left (by omega : t / 2 + 1 ≤ X'.length),
      min_eq_left (by omega : t / 2 + 1 ≤ X.length)]
    congr 1
    apply List.filter_congr
    intro i hi
    rw [List.mem_range] at hi
    rw [getD_prefix px (by omega : i < X.length)]

theorem Cursor.to_batch {m : MachineState} {j s : Nat} {q : List (Nat × Nat)} {l r : St}
    {X Y : List Ent} (h : Cursor m j l r s q) (px : l.es <+: X) (py : r.es <+: Y) :
    CursorB m j X Y s q := by
  obtain ⟨lx, ly, h⟩ := h
  rcases h with zero | ⟨t, c, rfl, st, hc, cur, hq⟩
  · exact .inl zero
  · refine .inr ⟨t, c, rfl, st, hc, ?_, cur, ?_⟩
    · have := px.length_le
      have := py.length_le
      unfold partners at hc
      split <;> omega
    · rw [newP_extend lx ly px py]
      exact hq

/-! ### The pending frames and completed prefixes -/

def retryHeap (x : Half) : Heap :=
  flatten rootShapes.2 x.r (flatten rootShapes.1 x.l fun _ => emptyNode)

structure BeforeBatch (m : MachineState) (A : Heap) (j : Nat) : Prop where
  done : (A j).done = 0
  use : (A j).use = []
  tip : 412 ≤ j → Node m j (A j).es tipLR 5
  join : j < 412 → Node m j (A j).es (joinLR j) (capAt j) ∧
    ∃ l r : St, (A (2 * j)).es = l.es ∧ (A (2 * j + 1)).es = r.es ∧
      Cursor m j l r (A j).s (A j).q

structure Descending (m : MachineState) (A H : Heap) (j : Nat) : Prop where
  pending : ∀ k, 2 ≤ k → k ≤ j → H k = A k ∧ BeforeBatch m A k
  complete : ∀ k, j < k → k < 824 →
    (A k).es <+: (H k).es.take (H k).done ∧ (H k).done ≤ (H k).es.length

variable {m : MachineState} {A H : Heap} {j : Nat}

theorem Descending.tip (d : Descending m A H j) (hj : 412 ≤ j) :
    Node m j (H j).es tipLR 5 := by
  obtain ⟨e, b⟩ := d.pending j (by omega) le_rfl
  rw [e]
  exact b.tip hj

theorem Descending.join (d : Descending m A H j) (lo : 2 ≤ j) (hi : j < 412) :
    Node m j (H j).es (joinLR j) (capAt j) ∧
    CursorB m j ((H (2 * j)).es.take (H (2 * j)).done)
      ((H (2 * j + 1)).es.take (H (2 * j + 1)).done) (H j).s (H j).q ∧
    (H j).s ≤ (H (2 * j)).done + (H (2 * j + 1)).done := by
  obtain ⟨e, b⟩ := d.pending j lo le_rfl
  obtain ⟨n, l, r, el, er, c⟩ := b.join hi
  obtain ⟨pl, ll⟩ := d.complete (2 * j) (by omega) (by omega)
  obtain ⟨pr, lr⟩ := d.complete (2 * j + 1) (by omega) (by omega)
  rw [el] at pl
  rw [er] at pr
  rw [e]
  refine ⟨n, c.to_batch pl pr, ?_⟩
  have left := pl.length_le
  have right := pr.length_le
  rw [List.length_take, min_eq_left ll, c.1] at left
  rw [List.length_take, min_eq_left lr, c.2.1] at right
  omega

/-! ### Every nonroot frame belongs to one of the two shapes -/

private theorem top_mem (S : Shape) : S.top ∈ S.nodes := by
  cases S <;> exact List.mem_cons_self

private theorem child_mem : ∀ (S : Shape), Wf S → ∀ k ∈ S.nodes, k < 412 →
    2 * k ∈ S.nodes ∧ 2 * k + 1 ∈ S.nodes
  | .tip i, w, k, h, hk => by
    rw [Shape.nodes, List.mem_singleton] at h
    have := w.1
    omega
  | .join i l r, w, k, h, hk => by
    obtain ⟨-, -, el, er, wl, wr⟩ := w
    rw [Shape.nodes, List.mem_cons, List.mem_append] at h
    rw [Shape.nodes]
    rcases h with rfl | hl | hr
    · exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (el ▸ top_mem l)),
        List.mem_cons_of_mem _ (List.mem_append_right _ (er ▸ top_mem r))⟩
    · obtain ⟨a, b⟩ := child_mem l wl k hl hk
      exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _ a),
        List.mem_cons_of_mem _ (List.mem_append_left _ b)⟩
    · obtain ⟨a, b⟩ := child_mem r wr k hr hk
      exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ a),
        List.mem_cons_of_mem _ (List.mem_append_right _ b)⟩

theorem root_covers (k : Nat) (lo : 2 ≤ k) (hi : k < 824) :
    k ∈ rootShapes.1.nodes ∨ k ∈ rootShapes.2.nodes := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases h : k < 4
    · rcases show k = 2 ∨ k = 3 by omega with rfl | rfl
      · exact .inl (top_mem rootShapes.1)
      · exact .inr (top_mem rootShapes.2)
    have parent (S : Shape) (w : Wf S) (p : k / 2 ∈ S.nodes) : k ∈ S.nodes := by
      obtain ⟨l, r⟩ := child_mem S w _ p (by omega)
      rcases show 2 * (k / 2) = k ∨ 2 * (k / 2) + 1 = k by omega with e | e
      · rwa [e] at l
      · rwa [e] at r
    exact (ih (k / 2) (by omega) (by omega) (by omega)).imp
      (parent _ root_kids.wl) (parent _ root_kids.wr)

/-! ### Read back the two flattened representations -/

private theorem read_flatten : ∀ (S : Shape) (st : St) (H : Heap),
    Wf S → S.nodes.Nodup → Rep m S st → (∀ i ∈ S.nodes, A i = flatten S st H i) →
    (A S.top).es = st.es ∧ ∀ i ∈ S.nodes, BeforeBatch m A i
  | .tip j, .tip es, H, w, _, n, eq => by
    have e := eq j List.mem_cons_self
    rw [flatten, setH, if_pos rfl] at e
    refine ⟨by rw [Shape.top, e]; rfl, ?_⟩
    intro i hi
    rw [Shape.nodes, List.mem_singleton] at hi
    subst i
    exact ⟨by rw [e], by rw [e], fun _ => by rw [e]; exact n,
      fun hj => False.elim (Nat.not_lt_of_ge w.1 hj)⟩
  | .join j sl sr, .join es l r s q, H, w, nd, ⟨n, rl, rr, c⟩, eq => by
    obtain ⟨-, hj, el, er, wl, wr⟩ := w
    rw [Shape.nodes, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at nd
    obtain ⟨⟨nl, nr⟩, dl, dr, dis⟩ := nd
    rw [Shape.nodes] at eq
    simp only [flatten] at eq
    have e := eq j List.mem_cons_self
    rw [flatten_outside _ _ _ _ nr, flatten_outside _ _ _ _ nl, setH, if_pos rfl] at e
    let H₀ := setH H j ⟨es, s, q, 0, []⟩
    obtain ⟨le, lp⟩ := read_flatten sl l H₀ wl dl rl (by
      intro i hi
      rw [eq _ (List.mem_cons_of_mem _ (List.mem_append_left _ hi)),
        flatten_outside _ _ _ _ (fun h => dis i hi i h rfl)])
    obtain ⟨re, rp⟩ := read_flatten sr r (flatten sl l H₀) wr dr rr
      (fun i hi => eq _ (List.mem_cons_of_mem _ (List.mem_append_right _ hi)))
    rw [el] at le
    rw [er] at re
    refine ⟨by rw [Shape.top, e]; rfl, ?_⟩
    intro i hi
    rw [Shape.nodes, List.mem_cons, List.mem_append] at hi
    rcases hi with rfl | h | h
    · exact ⟨by rw [e], by rw [e], fun h => False.elim (Nat.not_le_of_gt hj h),
        fun _ => by rw [e]; exact ⟨n, l, r, le, re, c⟩⟩
    · exact lp i h
    · exact rp i h
  | .tip _, .join _ _ _ _ _, _, _, _, h, _ => h.elim
  | .join _ _ _, .tip _, _, _, _, h, _ => h.elim

theorem descending_start {x : Half} (l : Rep m rootShapes.1 x.l) (r : Rep m rootShapes.2 x.r) :
    Descending m (retryHeap x) (retryHeap x) 823 := by
  refine ⟨fun k lo hi => ⟨rfl, ?_⟩, by intro k lo hi; omega⟩
  rcases root_covers k lo (by omega) with hl | hr
  · exact (read_flatten (A := retryHeap x) _ _ (fun _ => emptyNode) root_kids.wl root_nodes.1 l
      (fun i h => flatten_outside _ _ _ _ (root_kids.dlr i h))).2 k hl
  · exact (read_flatten (A := retryHeap x) _ _ (flatten rootShapes.1 x.l fun _ => emptyNode)
      root_kids.wr root_nodes.2 r (fun _ _ => rfl)).2 k hr

theorem passAt.descending {T : Leaves} {x : Half} (h : passAt T (.retry x) m) :
    Descending m (retryHeap x) (retryHeap x) 823 := by
  obtain ⟨⟨s, o⟩, -⟩ := h
  rw [RootOut] at o
  obtain ⟨-, -, u, -, -, -, l, r, -, -, -, same⟩ := o
  exact descending_start (Rep.congr _ _ (fun p _ => same p) l)
    (Rep.congr _ _ (fun p _ => same p) r)

#print axioms newP_extend
#print axioms Cursor.to_batch
#print axioms Descending.tip
#print axioms Descending.join
#print axioms root_covers
#print axioms descending_start
#print axioms passAt.descending

end Alias29.U2752.Top.Mem
