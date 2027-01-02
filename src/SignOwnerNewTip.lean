import SignMenuNextReady

/-! After the parent draw, the seeker either revisits a nonempty
leaf or descends once more through the untouched sibling subtree.
Neither route writes memory. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

open TopSeek
variable {s t : MachineState} {h : Height} {p b : Word} {k f z n o : Nat}

/-- Execute the root, full-list and child tests for an available nonroot frame. -/
theorem OpenNode.test (a : OpenNode s p b) (pc : s.pc = h.seek)
    (ptr : s.getReg .x4 = p) (span : Span p 64) (ref : s.getReg .x6 = 0x101040)
    (ne : p ≠ 0x101040) :
    ∃ t, Steps image s 6 6 t ∧ t.pc = loc h.seek (if b == 0 then 65 else 6) ∧
      t.getReg .x4 = p ∧ Kept s t := by
  obtain ⟨t,step,here,pos,keep⟩ := h.site.seek pc (by rw [ptr]; exact span)
  have nr : root s = false := by rw [root,ptr,ref]; exact beq_eq_false_iff_ne.mpr ne
  have room : full s = false := by rw [full,field,field,ptr,a.room]; rfl
  have lf : TopSeek.tip s = (b == 0) := by rw [TopSeek.tip,field,ptr,a.left]
  simp only [seekCost,OwnerSeek.seekPC,nr,room,lf,Bool.false_eq_true,if_false] at step here
  exact ⟨_,step,here,pos.trans ptr,keep⟩

theorem Height.thirdSpan (h : Height) : Span h.thirdPtr 64 := by
  cases h <;> unfold Span <;> decide

theorem NextReady.sibling (a : NextReady h s) (pc : s.pc = h.seek)
    (ptr : s.getReg .x4 = h.parentPtr+64) (ref : s.getReg .x6 = 0x101040)
    (mode : s.getReg .x7 = 0) :
    ∃ t, Steps image s 24 24 t ∧ t.pc = h.tip ∧ t.getReg .x4 = h.thirdPtr ∧ Kept s t := by
  have span : Span (h.parentPtr+64) 64 := by cases h <;> unfold Span <;> decide
  have node : OpenNode s (h.parentPtr+64) h.thirdPtr := ⟨a.right,a.child⟩
  obtain ⟨u,step,here,pos,keep⟩ := node.test pc ptr span ref (by cases h <;> decide)
  rw [if_neg (by cases h <;> decide)] at here
  have fresh := a.kept keep
  have step0 : u.getWord32 (h.parentPtr+64+24) = 0 := by
    rw [getWord32_eq,(aligned_add _ 24 span.1).1,(aligned_add _ 24 span.1).2,
      show alignToDword 24 = (24 : Word) from rfl,fresh.fresh]
    rfl
  have cur0 : u.getWord32 (h.parentPtr+64+28) = 0 := by
    rw [getWord32_eq,(aligned_add _ 28 span.1).1,(aligned_add _ 28 span.1).2,
      show alignToDword 28 = (24 : Word) from rfl,fresh.fresh]
    rfl
  obtain ⟨v,go,next,child,k'⟩ := h.site.shared.first_child here pos
    ((keep.regs _ (by decide)).trans mode) span rfl step0 cur0
  have left := fresh.child
  rw [word_eq_getWord32 span.1] at left
  have all := keep.trans k'
  have side := a.kept all
  have leaf : OpenNode v h.thirdPtr 0 := ⟨side.room,side.leaf⟩
  obtain ⟨t,endStep,atTip,pos',last⟩ := leaf.test next (child.trans left)
    h.thirdSpan ((all.regs _ (by decide)).trans ref) (by cases h <;> decide)
  exact ⟨_,(step.trans go).trans endStep,atTip.trans (by cases h <;> rfl),pos',all.trans last⟩

/-- The entry frame, list, existing length and owner are tied to the selected
child and the exact number of ordinary steps. -/
inductive Target (h : Height) : Word → Nat → Nat → Nat → Nat → Nat → Prop
  | again : Target h (atByte h.firstFrame) 6 h.firstFrame h.firstList 1 0
  | third : Target h (h.parentPtr+64) 24 h.thirdFrame h.thirdList 0 2

theorem NextReady.reach (a : NextReady h s) (pc : s.pc = h.seek)
    (ref : s.getReg .x6 = 0x101040) (mode : s.getReg .x7 = 0)
    (choice : s.getReg .x4 = atByte h.firstFrame ∨ s.getReg .x4 = h.parentPtr+64) :
    ∃ t k f z n o, Target h (s.getReg .x4) k f z n o ∧ Steps image s k k t ∧
      t.pc = h.tip ∧ t.getReg .x4 = atByte f ∧ Kept s t := by
  rcases choice with ptr|ptr
  · have node : OpenNode s (atByte h.firstFrame) 0 := ⟨by rw [a.firstEnd]; exact a.space,a.tip⟩
    obtain ⟨t,step,here,pos,keep⟩ := node.test pc ptr h.leftSpan ref (by cases h <;> decide)
    exact ⟨t,6,h.firstFrame,h.firstList,1,0,ptr.symm ▸ Target.again,step,
      here.trans (by cases h <;> rfl),pos,keep⟩
  · obtain ⟨t,step,here,pos,keep⟩ := a.sibling pc ptr ref mode
    exact ⟨t,24,h.thirdFrame,h.thirdList,0,2,ptr.symm ▸ Target.third,step,here,pos,keep⟩

theorem Target.entry (target : Target h p k f z n o) (a : NextReady h t)
    (pc : t.pc = h.tip) (ptr : t.getReg .x4 = atByte f) (params : Menu.Parameters t) :
    OwnerMenu.Entry t h.tip f z n ∧ OwnerTip.read t (f+40) = o := by
  have aligned : (atByte f).toNat % 8 = 0 := by cases target <;> cases h <;> decide
  have number : OwnerTip.read t (f+40) = o := by
    rw [← word_read aligned]
    cases target
    · exact congrArg BitVec.toNat a.owner
    · exact congrArg BitVec.toNat a.number
  refine ⟨⟨⟨ptr,?_,?_,?_,?_,?_,?_⟩,?_,pc,?_,?_,?_,?_,?_,a.ports,params.table,params.digits⟩,number⟩
  · cases target <;> cases h <;> decide
  · have x := word_read aligned t 0
    rw [Nat.add_zero] at x
    rw [← x]
    cases target
    · exact (congrArg BitVec.toNat a.first).trans (by cases h <;> rfl)
    · exact (congrArg BitVec.toNat a.start).trans (by cases h <;> rfl)
  · rw [← word_read aligned]
    cases target
    · exact (congrArg BitVec.toNat a.firstEnd).trans (by cases h <;> rfl)
    · exact (congrArg BitVec.toNat a.finish).trans (by cases h <;> rfl)
  · cases target <;> cases h <;> decide
  · cases target <;> cases h <;> decide
  · cases target <;> cases h <;> decide
  · cases h <;> unfold OwnerMenu.Site <;> decide
  · cases target <;> cases h <;> decide
  · cases target <;> cases h <;> decide
  · cases target <;> cases h <;> decide
  · rw [number]; cases target <;> decide
  · cases target <;> decide

end Alias29.U2752.Signer.Scan.Stores.Owner
