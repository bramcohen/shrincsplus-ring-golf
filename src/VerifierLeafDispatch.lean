import VerifierLeafLoad
import VerifierLeafEdit

/-! Follow both arms of the shared dispatcher. The edit starts from the
first answer in place at 4112, leaving the tree and nonce intact. -/
namespace Alias29.U2752.Verifier.Leaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PairWrite (Ends src)
open LeafDispatch (Answer Ports Block)
open VerifyPlan (candidate)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 240000
open LeafDispatch (branched edited Reply)

variable {v t : MachineState} {p : Packet} {a : Answer}

theorem Ready.path (r : Ready v p) (a : Answer) :
    if candidate.doubled p.layer then
      ∃ t, Steps image (writeHash v a) 12 12 t ∧ Issued.QueryAt image (p.repeatQuery a) t ∧
        ∀ b, LeafDispatch.Output v (writeHash t b) b
    else ∃ t, Steps image (writeHash v a) 4 4 t ∧ LeafDispatch.Output v t a := by
  let t := branched (writeHash v a) v.pc p.layer
  have jump : Steps image (writeHash v a) 4 4 t :=
    LeafDispatch.branch (i := p.layer) r.site rfl r.layer
  have pc : t.pc = if candidate.doubled p.layer then v.pc + 20#64 else v.pc + 56#64 := rfl
  have f : LeafDispatch.Frame v t := (r.ports.frame a).trans
    ⟨LeafDispatch.branch_regs _ _ _,fun w _ => LeafDispatch.branch_mem _ _ _ w⟩
  have ans : Reply t a := by
    simp only [t,Reply,LeafDispatch.branch_mem]
    exact r.ports.reply a
  split
  · rename_i twice
    rw [if_pos twice] at pc
    let u := edited t v.pc
    have src := (r.ports.after f).src
    have data : Block u (p.again a) := by
      refine editBlock (p := p) (base := v.pc) (r.ports.after f) ?_ ?_ ans
      · rw [show t.getMem 4096 = (writeHash v a).getMem 4096 from
          LeafDispatch.branch_mem _ _ _ _,r.ports.other _ _ (by decide)]
        exact r.contents 0 (by decide)
      · rw [show t.getMem 4104 = (writeHash v a).getMem 4104 from
          LeafDispatch.branch_mem _ _ _ _,r.ports.other _ _ (by decide)]
        exact r.contents 1 (by decide)
    have f' : LeafDispatch.Frame v u := f.trans (LeafDispatch.edit_frame src)
    have ru := r.ports.after f'
    refine ⟨u,jump.trans (LeafDispatch.edit_steps r.site pc src),
      ⟨(CodeAt.fetch_at r.site 13 0x73 rfl u rfl).trans rfl,
        ru.mode,ru.valid,ru.query data⟩,?_⟩
    intro b
    refine ⟨?_,ru.reply b,f'.trans (ru.frame b)⟩
    change v.pc + 52#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  · rename_i once
    rw [if_neg once] at pc
    exact ⟨t,jump,pc,ans,f⟩

theorem Ready.segment (r : Ready v p) :
    Segment image (fun t => ∃ a, LeafDispatch.Output v t a) v (candidate.leaf p.layer)
      (LeafDispatch.ordinary p.layer) := by
  have q := r.first
  have run : Segment image (fun t => ∃ a, LeafDispatch.Output v t a) v
      ((hashInput v).blocks + (if candidate.doubled p.layer then 1 else 0))
      (LeafDispatch.ordinary p.layer) := by
    refine .hash q.op q.mode q.valid ?_
    intro a
    have path := r.path a
    unfold LeafDispatch.ordinary
    split
    · rename_i twice
      rw [if_pos twice] at path
      obtain ⟨t,st,q',done⟩ := path
      have tail : Segment image (fun t => ∃ b, LeafDispatch.Output v t b) t ((hashInput t).blocks + 0) 0 :=
        .hash q'.op q'.mode q'.valid (fun b => .next ⟨b,done b⟩)
      rw [q'.input] at tail
      exact .steps st tail
    · rename_i once
      rw [if_neg once] at path
      obtain ⟨t,st,out⟩ := path
      exact .steps st (.next ⟨a,out⟩)
  rw [q.input] at run
  unfold VerifyPlan.leaf
  cases h : candidate.doubled p.layer <;> rw [h] at run <;> exact run

end Alias29.U2752.Verifier.Leaf
