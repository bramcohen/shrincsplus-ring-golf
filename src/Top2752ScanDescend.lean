import Top2752ScanFlatten
import Top2752ScanTipBatch

/-!
# Preserving the recovery heap over a batch step

On every branch of `batchNode`, the old list survives inside the completed prefix. At
a join, `moreB` only appends to the old list, and `useB` may append further entries but
the model marks precisely the length before those extra entries.

* `Descending.advance` moves the boundary down one frame whenever the pending frames'
  original words are preserved.
* `TipDone.descending` discharges that memory premise at a tip, using the actual write
  exclusions of `tip_batch`. `Descending.tip_batch` combines the two results.

This is the pending-frame and complete-prefix part of the traversal. It does not give
the machine execution at joins or maintain the output layout of finished frames.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

/-! ### Completion only appends entries -/

theorem tipsB_prefix (T : Leaves) (j : Nat) : ∀ (n : Nat) (es : List Ent),
    PathInv (fun xs => es <+: xs) (tipsB T j n es)
  | 0, es => List.prefix_refl es
  | n + 1, es => by
    unfold tipsB
    refine PathInv.bind (Out.all _) fun e _ => ?_
    exact (tipsB_prefix T j n (es ++ [e])).mono fun _ h => (List.prefix_append _ _).trans h

theorem moreB_prefix (j n : Nat) (le re X Y : List Ent) :
    ∀ (fuel : Nat) (es : List Ent) (s : Nat) (q : List (Nat × Nat)),
      PathInv (fun xs => es <+: xs) (moreB j n le re X Y fuel es s q)
  | 0, es, _, _ => List.prefix_refl es
  | f + 1, es, s, q => by
    unfold moreB
    split
    · exact List.prefix_refl es
    · split
      · refine PathInv.bind (Out.all _) fun e _ => ?_
        exact (moreB_prefix j n le re X Y f (es ++ [e]) s _).mono fun _ h =>
          (List.prefix_append _ _).trans h
      · split
        · exact moreB_prefix j n le re X Y f es _ _
        · exact List.prefix_refl es

theorem useB_prefix (j : Nat) (le re F : List Ent) :
    ∀ (ps : List (Nat × Nat)) (es : List Ent) (out : List Nat),
      PathInv (fun xs => es <+: xs.1) (useB j le re F ps es out)
  | [], es, _ => List.prefix_refl es
  | _ :: ps, es, out => by
    unfold useB
    split
    · exact useB_prefix j le re F ps es _
    · refine PathInv.bind (Out.all _) fun e _ => ?_
      exact (useB_prefix j le re F ps (es ++ [e]) _).mono fun _ h =>
        (List.prefix_append _ _).trans h

structure Completed (H : Heap) (j : Nat) (H' : Heap) : Prop where
  other : ∀ i, i ≠ j → H' i = H i
  old : (H j).es <+: (H' j).es.take (H' j).done
  bound : (H' j).done ≤ (H' j).es.length

variable {m t : MachineState} {A H H' : Heap} {j : Nat}

private theorem completed_set {F es : List Ent} (p : (H j).es <+: F) (q : F <+: es)
    (out : List Nat) : Completed H j (setH H j ⟨es, (H j).s, (H j).q, F.length, out⟩) := by
  refine ⟨fun i hi => by rw [setH, if_neg hi], ?_, ?_⟩
  · rw [setH, if_pos rfl]
    show (H j).es <+: es.take F.length
    obtain ⟨xs, rfl⟩ := q
    rw [List.take_left' rfl]
    exact p
  · rw [setH, if_pos rfl]
    exact q.length_le

theorem batchNode_completed (T : Leaves) (j : Nat) (H : Heap) :
    PathInv (Completed H j) (batchNode T j H) := by
  unfold batchNode
  split
  · refine PathInv.bind (tipsB_prefix _ _ _ _) fun es h => ?_
    exact completed_set h (List.prefix_refl es)
      (loneB es (List.range es.length))
  · refine PathInv.bind (moreB_prefix _ _ _ _ _ _ _ _ _ _) fun F h => ?_
    refine PathInv.bind (useB_prefix _ _ _ _ _ _ _) fun r hr => ?_
    exact completed_set h hr (loneB r.1 r.2)

/-! ### Moving the boundary -/

theorem BeforeBatch.keep (b : BeforeBatch m A j) (lo : 2 ≤ j)
    (same : ∀ p, Own j (HT3.Frames.capacity j) p → t.getMem p = m.getMem p) :
    BeforeBatch t A j := by
  refine ⟨b.done, b.use, fun h => ?_, fun h => ?_⟩
  · rw [cap_tip h] at same
    exact node_congr same (b.tip h)
  · obtain ⟨n, l, r, el, er, c⟩ := b.join h
    rw [capacity_eq lo] at same
    exact ⟨node_congr same n, l, r, el, er, cursor_congr (same _ (.inr (.inl rfl))) c⟩

theorem Descending.advance (d : Descending m A H j) (lo : 2 ≤ j) (c : Completed H j H')
    (same : ∀ k, 2 ≤ k → k < j → ∀ p, Own k (HT3.Frames.capacity k) p →
      t.getMem p = m.getMem p) : Descending t A H' (j - 1) := by
  constructor
  · intro k hk h
    obtain ⟨e, b⟩ := d.pending k hk (by omega)
    exact ⟨(c.other _ (by omega)).trans e, b.keep hk (same k hk (by omega))⟩
  · intro k hk h
    by_cases eq : k = j
    · subst k
      rw [← (d.pending j lo le_rfl).1]
      exact ⟨c.old, c.bound⟩
    · rw [c.other k eq]
      exact d.complete k (by omega) h

/-! ### Memory exclusion at a tip -/

variable {T : Leaves} {b : Word} {im : Image}

theorem TipDone.descending (h : TipDone m T b j H t H') (hj : 412 ≤ j) (hi : j < 824)
    (d : Descending m A H j) (c : Completed H j H') : Descending t A H' (j - 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, same⟩ := h
  refine d.advance (by omega) c ?_
  intro k hk kj p hp
  have kh : k < 824 := by omega
  have mono := lists_mono kj hi
  obtain ⟨-, -, ad, -, low⟩ := out_facts j hi
  rw [cap_tip hj] at ad
  obtain ⟨-, -, adk, topk, lowk⟩ := out_facts k kh
  obtain ⟨na, nb⟩ := own_area kh hi (by omega) le_rfl hp
  apply same
  · rintro (buf | e | ⟨l, u⟩)
    · exact nb buf
    · exact na (.inl e)
    · exact na (.inr (.inr ⟨l, by rw [cap_tip hj]; exact u⟩))
  · rcases hp with rfl | rfl | ⟨i, hn, a, ha, rfl⟩
    · left; rw [frame_nat kh (by decide)]; omega
    · left; rw [frame_nat kh (by decide)]; omega
    · right; rw [slot_nat (j := k) (i := i) (d := 8 * a) (by omega) (by omega)]; omega
  · left
    rcases hp with rfl | rfl | ⟨i, hn, a, ha, rfl⟩
    · rw [frame_nat kh (by decide)]; omega
    · rw [frame_nat kh (by decide)]; omega
    · rw [slot_nat (j := k) (i := i) (d := 8 * a) (by omega) (by omega)]; omega

theorem Descending.tip_batch (d : Descending m A H j) (c : HT3.Matched.Blocks im b)
    (hj : 412 ≤ j) (hi : j < 824) (pc : m.pc = TopCombine.loc b 141)
    (p4 : m.getReg .x4 = addr j) (p7 : m.getReg .x7 = 1) (env : Env m T j) :
    SimRun im m (batchNode T j H) (111 * 5 + 4 + 86)
      (fun t H' c => TipDone m T b j H t H' ∧ Fair c ∧ Descending t A H' (j - 1)) := by
  have run := Mem.tip_batch c T hj hi H pc p4 p7 env (d.tip hj)
  refine (run.inv (batchNode_completed T j H)).conseq le_rfl ?_
  rintro t H' cost ⟨⟨h, fair⟩, ch⟩ -
  exact ⟨h, fair, h.descending hj hi d ch⟩

#print axioms batchNode_completed
#print axioms BeforeBatch.keep
#print axioms Descending.advance
#print axioms TipDone.descending
#print axioms Descending.tip_batch

end Alias29.U2752.Top.Mem
