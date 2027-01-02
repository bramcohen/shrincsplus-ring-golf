import SignOwnerParent

/-! At step one the lazy parent selects its right child. The frame
is not full and the zero left pointer routes directly to the next
menu at the same code site. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

open TopSeek
variable {h : Height} {s t u : MachineState} {q : Hash}

private theorem next_node {p : Word} {tip : Bool} (pc : s.pc = h.seek)
    (ptr : s.getReg .x4 = p) (span : Span p 64) (ref : s.getReg .x6 = 0x101040)
    (ne : p ≠ 0x101040) (space : (word s p 4).ult (word s p 8) = true)
    (test : (word s p 16 == 0) = tip) :
    ∃ t, Steps image s 6 6 t ∧ t.pc = loc h.seek (if tip then 65 else 6) ∧
      t.getReg .x4 = p ∧ Kept s t := by
  obtain ⟨t,step,here,pos,k⟩ := h.site.seek pc (by rw [ptr]; exact span)
  have nr : root s = false := by rw [root,ptr,ref]; exact beq_eq_false_iff_ne.mpr ne
  have room : full s = false := by rw [full,field,field,ptr,space]; rfl
  have lf : TopSeek.tip s = tip := by rw [TopSeek.tip,field,ptr]; exact test
  simp only [seekCost,OwnerSeek.seekPC,nr,room,lf,Bool.false_eq_true,if_false] at step here
  exact ⟨_,step,here,pos.trans ptr,k⟩

private theorem right_child (pc : s.pc = loc h.seek 6) (ptr : s.getReg .x4 = h.parentPtr)
    (mode : s.getReg .x7 = 0) (step : s.getMem (h.parentPtr+24) = 1)
    (left : word s h.parentPtr 16 = atByte h.firstFrame) :
    ∃ t, Steps image s 12 12 t ∧ t.pc = h.seek ∧ t.getReg .x4 = h.secondPtr ∧ Kept s t := by
  obtain ⟨t,run,next,pre⟩ := h.site.shared.join pc (by rw [ptr]; exact h.parentSpan)
  have one : field s 24 = 1 := by
    rw [field,ptr,word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,step]; rfl
  have empty : field s 28 = 0 := by
    rw [field,ptr,word,show alignToDword (BitVec.ofNat 64 28) = 24 from rfl,step]; rfl
  have inactive : TopSeek.live s = false := by rw [TopSeek.live,empty]; rfl
  have lazy : batch s = false := by rw [batch,mode]; rfl
  have pos := pre.frame
  simp only [joinCost,joinPC,inactive,lazy,Bool.false_eq_true,Bool.false_or,if_false] at run next pos
  rw [draw,one,field,ptr,left] at pos
  rw [loc,Nat.mul_zero,BitVec.add_zero] at next
  exact ⟨_,run,next,pos.trans (by cases h <;> rfl),pre.toKept⟩

theorem Adjacent.right_tip (a : Adjacent h s) (pc : s.pc = h.seek)
    (ptr : s.getReg .x4 = h.parentPtr) (root : s.getReg .x6 = 0x101040)
    (mode : s.getReg .x7 = 0) (step : s.getMem (h.parentPtr+24) = 1) :
    ∃ t, Steps image s 24 24 t ∧ t.pc = h.tip ∧ t.getReg .x4 = h.secondPtr ∧ Kept s t := by
  obtain ⟨u,test,next,node,k⟩ := next_node (h := h) (tip := false) pc ptr h.parentSpan root
    (by cases h <;> decide) a.parentRoom (by rw [a.left]; cases h <;> rfl)
  have up := a.keep (t := u) (fun x _ _ => congrFun k.mem x)
  obtain ⟨v,descend,here,child,post⟩ := right_child (h := h) next node
    ((k.regs _ (by decide)).trans mode) ((congrFun k.mem _).trans step) up.left
  have keep := k.trans post
  have side := a.keep (t := v) (fun x _ _ => congrFun keep.mem x)
  obtain ⟨t,last,doneAt,ptr',tail⟩ := next_node (h := h) (tip := true) here child h.rightSpan
    ((keep.regs _ (by decide)).trans root) (by cases h <;> decide) side.room (by rw [side.leaf]; rfl)
  exact ⟨_,(test.trans descend).trans last,doneAt.trans (by cases h <;> rfl),ptr',keep.trans tail⟩

theorem Adjacent.number (a : Adjacent h t) : OwnerTip.read t (h.secondFrame+40) = 1 := by
  rw [← word_read h.rightSpan.1]
  exact congrArg BitVec.toNat a.owner

theorem Adjacent.entry (a : Adjacent h t) (pc : t.pc = h.tip)
    (ptr : t.getReg .x4 = h.secondPtr) (ports : Cached.Ports t) (params : Menu.Parameters t) :
    OwnerMenu.Entry t h.tip h.secondFrame h.secondList 0 := by
  refine ⟨⟨ptr,?_,?_,?_,?_,?_,?_⟩,?_,pc,?_,?_,?_,?_,by decide,ports,params.table,params.digits⟩
  · cases h <;> decide
  · have x := word_read h.rightSpan.1 t 0
    rw [Nat.add_zero] at x
    have val := x.symm.trans (congrArg BitVec.toNat a.start)
    exact val.trans (by cases h <;> rfl)
  · rw [← word_read h.rightSpan.1]
    exact (congrArg BitVec.toNat a.finish).trans (by cases h <;> rfl)
  · cases h <;> decide
  · cases h <;> decide
  · cases h <;> decide
  · cases h <;> unfold OwnerMenu.Site <;> decide
  · cases h <;> decide
  · cases h <;> decide
  · cases h <;> decide
  · rw [a.number]; decide

structure SecondVisit (h : Height) (s t : MachineState) : Prop extends Increment h s t where
  adjacent : Adjacent h t
  root : t.getReg .x6 = 0x101040
  pass : t.getReg .x7 = 0
  twin : t.getReg .x26 = 0
  radix : t.getReg .x27 = 131
  params : Menu.Parameters t
  entry : OwnerMenu.Entry t h.tip h.secondFrame h.secondList 0

theorem Increment.outside (a : Increment h s t) (x : Word)
    (away : x.toNat < 0x101000 ∨ 0x103000 ≤ x.toNat) : t.getMem x = s.getMem x := by
  apply a.mem
  intro eq
  rw [eq] at away
  cases h <;> revert away <;> decide

theorem Resumed.second (r : Resumed h q s t) (f : FreshPair h t) :
    ∃ u, Steps image t 45 45 u ∧ SecondVisit h t u := by
  obtain ⟨v,up,pc,ptr,inc⟩ := r.parent f
  obtain ⟨w,z,first,out⟩ := r.visit
  have root := (out.saved _ (by decide)).trans first.tip.root
  have a := f.toAdjacent.keep (t := v) (fun x _ => inc.mem x)
  obtain ⟨u,down,here,node,kept⟩ := a.right_tip pc ptr
    ((inc.regs _ (by decide)).trans root) ((inc.regs _ (by decide)).trans r.pass) inc.stored
  have move := inc.thenKeep kept
  have after := a.keep (t := u) (fun x _ _ => congrFun kept.mem x)
  have ports : Cached.Ports u :=
    ⟨(move.regs _ (by decide)).trans out.ports.state,(move.regs _ (by decide)).trans out.ports.mode,
      (move.regs _ (by decide)).trans out.ports.src,(move.regs _ (by decide)).trans out.ports.len,
      (move.regs _ (by decide)).trans out.ports.dst⟩
  have params : Menu.Parameters t := by
    refine first.params.keep (.of_keeps (out.keeps first.entry)) (out.frame _ ?_ ?_ ?_ ?_)
    · exact ⟨.inl (by decide),.inl (by decide)⟩
    · cases h <;> decide
    · cases h <;> decide
    · intro i eq; cases eq
  have final := params.keep (t := u) (fun x hx => move.outside x (by omega))
    (move.outside _ (by decide))
  exact ⟨_,up.trans down,move,after,(move.regs _ (by decide)).trans root,
    (move.regs _ (by decide)).trans r.pass,(move.regs _ (by decide)).trans r.twin,
    (move.regs _ (by decide)).trans r.radix,final,after.entry here node ports final⟩

attribute [local irreducible] RingRows.price

/-- The first tip and the right sibling, with no assumptions on the
initial heap or parent cursor. -/
theorem from_ring_second (q : Hash) (a : Menu.Parameters s) (pc : s.pc = 0x69cc)
    (base : s.getReg .x2 = 0x18d0) (height : s.getMem 4376 = h.value) :
    PaidSign.Piece image q (fun t => ∃ v, Resumed h q s v ∧
      Steps image v 45 45 t ∧ SecondVisit h v t) s (RingRows.price h.value.toNat 44 + 49) := by
  obtain ⟨v,r,inst,first⟩ := Menu.to_seek_installed q a pc base height
  obtain ⟨t,run,tip,keep⟩ := first.seek.first_tip inst
  have params := first.parameters.keep (t := t) (fun x _ => congrFun keep.mem x)
    (congrFun keep.mem _)
  have count : 0 < h.count := by cases h <;> decide
  have visit : FirstVisit h s t := ⟨tip,⟨v,first,keep⟩,params,
    tip.entry ((keep.regs _ (by decide)).trans first.state) params,
    fun i hi => (congrFun keep.mem _).trans (first.clear _ count i hi)⟩
  have pair := inst.freshPair.keep (t := t) (fun x _ => congrFun keep.mem x)
  have pre : RingRows.Run q s t (RingRows.price h.value.toNat 44) := r.trans (.steps run)
  refine (pre.piece (post := Eq t) rfl).bind ?_
  rintro _ rfl
  have menu := OwnerMenu.priced q visit.entry
  rw [visit.price] at menu
  refine PaidSign.Piece.bind (c := 0) menu ?_
  rintro u ⟨w,out⟩
  have resumed := visit.resume out
  obtain ⟨z,move,second⟩ := resumed.second (pair.after_menu visit.entry out)
  exact ⟨_,.steps move (.next ⟨u,resumed,move,second⟩)⟩

end Alias29.U2752.Signer.Scan.Stores.Owner
