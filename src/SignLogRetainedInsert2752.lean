import SignLogRetainedArchive2752

/-! See SignLogRetainedArchive2752.md. -/
noncomputable section
namespace Alias29.U2752.LogHeap.Logical.Traverse
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
variable {l : Layer} {I : Inputs} {H G K : Heap} {s : MachineState} {h : Hash}
  {Offer : Heap → MachineState → Prop} {Inv : Heap → Ledger → Prop} {L : Ledger}
  {j k li ri : ℕ} {c : Config}

theorem Archive.tip (old : Archive l I h H) (a : TipAt l I H s) (tw : Option ℕ) :
    Archive l I h (H.tipped l (tipAnswerH l I h H) tw) := by
  let v := tipAnswerH l I h H
  refine old.insert Rec.flagged tw
    (tipRec l v ((LowerFrames.w H.top.recs.length).truncate 32)
      (tipLabel l H v) (if tw.isSome then 1 else 0)) (fun _ => rfl) ?_ ?_ ?_
  · intro j ne
    simp only [Heap.tipped,Function.update_of_ne ne]
  · simp only [Heap.tipped,Function.update_self]
    cases tw <;> rfl
  · exact fun e => ⟨H,s,rfl,rfl,e,.inl ⟨a,rfl⟩⟩

theorem Archive.matchWrite (old : Archive l I h H) (a : MatchAt l I H s li ri)
    (tag : (H.leftRec li).tag = (H.rightRec ri).tag) (tw : Option ℕ) :
    Archive l I h (H.matched l li ri (h (pairQuery l I H li ri)) tw) := by
  refine old.insert Rec.flagged tw
    (pairRec l H li ri (h (pairQuery l I H li ri)) (LogHeap.modulus l (H.active / 2))
      (if tw.isSome then 1 else 0)) (fun _ => rfl) ?_ ?_ ?_
  · intro j ne
    simp only [Heap.matched,Function.update_of_ne ne]
  · simp only [Heap.matched,Function.update_self]
    cases tw <;> rfl
  · exact fun e => ⟨H,s,rfl,rfl,e,.inr ⟨li,ri,a,tag,rfl⟩⟩

theorem Archive.appendWrite (old : Archive l I h H) (a : MatchAt l I H s li ri)
    (tag : (H.leftRec li).tag = (H.rightRec ri).tag) :
    Archive l I h (H.appended l li ri (h (pairQuery l I H li ri))) := by
  let v := h (pairQuery l I H li ri)
  refine old.insert (fun x => x.linked (recAddr l H.active H.top.recs.length))
    (tagIdx H.top (H.label l v)).getLast?
    (pairRec l H li ri v (LogHeap.modulus l (H.active / 2)) 0) (fun _ => rfl) ?_ ?_ ?_
  · intro j ne
    simp only [Heap.appended,Function.update_of_ne ne]
  · simp only [Heap.appended,Function.update_self]
    change (appendedFrame l H li ri v).recs = _
    unfold appendedFrame amend
    cases (tagIdx H.top (H.label l v)).getLast? <;> rfl
  · exact fun e => ⟨H,s,rfl,rfl,e,.inr ⟨li,ri,a,tag,rfl⟩⟩

theorem Archive.restate (old : Archive l I h H) (n : ℕ) (cur : BitVec 32) :
    Archive l I h (H.restate n cur) := by
  apply old.same
  intro j
  by_cases e : j = H.active
  · subst j
    simp only [Heap.restate,Function.update_self,Heap.top]
  · simp only [Heap.restate,Function.update_of_ne e]

theorem hitTags (H : Heap) (p : ℕ) (hit : H.partTag p = H.drawnTag) :
    (H.leftRec (H.hitLeft p)).tag = (H.rightRec (H.hitRight p)).tag := by
  have side : H.top.step % 2 = 0 ∨ H.top.step % 2 = 1 := by omega
  rcases side with e|e
  · simp only [Heap.partTag,Heap.drawnTag,Heap.supplier,Heap.other,e,Nat.sub_zero,
      Nat.add_zero] at hit
    simp only [Heap.leftRec,Heap.rightRec,Heap.lc,Heap.hitLeft,Heap.hitRight,e,
      Nat.zero_ne_one,if_false]
    exact hit.symm
  · simp only [Heap.partTag,Heap.drawnTag,Heap.supplier,Heap.other,e,Nat.sub_self,
      Nat.add_zero] at hit
    simp only [Heap.leftRec,Heap.rightRec,Heap.lc,Heap.hitLeft,Heap.hitRight,e,if_true]
    exact hit

theorem Archive.row (old : Archive l I h H) (p : ℕ) :
    Archive l I h (rowNext l H p L).H ∧ Pending (rowNext l H p L) := by
  unfold rowNext
  split
  · exact ⟨old.restate _ _,trivial⟩
  · rename_i i e
    have hit : H.partTag (p+i) = H.drawnTag := by
      exact eq_of_beq ((firstHit_some _ _ _).mp e).2.2
    refine ⟨old.restate _ _,?_⟩
    have frame (n : ℕ) (cur : BitVec 32) (j : ℕ) :
        ((H.restate n cur).frame j).recs = (H.frame j).recs := by
      by_cases same : j = H.active
      · subst j
        simp only [Heap.restate,Function.update_self,Heap.top]
      · simp only [Heap.restate,Function.update_of_ne same]
    simp only [Pending,Heap.leftRec,Heap.rightRec,Heap.lc,Heap.cursored,frame]
    exact hitTags H (p+i) hit

theorem Archive.root (old : Archive l I h H) :
    Archive l I h (rootNext l H L).H ∧ Pending (rootNext l H L) := by
  unfold rootNext
  split <;> exact ⟨old.restate _ _,trivial⟩

#print axioms Archive.tip
#print axioms Archive.matchWrite
#print axioms Archive.appendWrite
#print axioms Archive.restate
#print axioms hitTags
#print axioms Archive.row
#print axioms Archive.root
end Alias29.U2752.LogHeap.Logical.Traverse
end
