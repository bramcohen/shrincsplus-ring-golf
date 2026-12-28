import Uniform2752JoinRestored
import Uniform2752JoinLazyStop

/-! When the offer callback requests another lazy pair it restores
the frame registers and tree word. Its scratch and saved-register
areas are disjoint from the input triples, producer frames and slots. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Stores.UpperOffer (regs Snapshot)
open LowerFrames (seekPC)
open TopBatch (read small w)
open JoinSweep (Restored ModeZero AtSeek)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

variable {l : Layer} {q : Hash} {s t : MachineState}

theorem Again.producers (again : Again q l s t) {x : Word}
    (hx : (0x80000 ≤ x.toNat ∧ x.toNat < 0xb2010) ∨ 0xb2070 ≤ x.toNat) :
    t.getMem x = s.getMem x := by
  refine again.done.frame x ⟨?_,by omega,by omega,?_⟩ ?_
  · unfold Stores.UpperOffer.Outside
    omega
  all_goals rintro rfl; exact absurd hx (by decide)

theorem Again.restored (again : Again q l s t) (pos : s.getMem 0xb2008 = s.getMem 0x2008) :
    Restored s t ∧ t.getMem 0xb2008 = t.getMem 0x2008 := by
  refine ⟨⟨again.next.pos.trans pos,?_,?_⟩,
    (again.producers (x := 0xb2008) (by decide)).trans again.next.pos.symm⟩
  all_goals
    intro z lo hi valid
    rw [TopBatch.read,TopBatch.read,WordMem.getWord32_eq,WordMem.getWord32_eq,again.producers (x := alignToDword (w z))
      (by rw [alignToDword_toNat,small (by have := valid.2;omega)];omega)]

theorem Again.lazy_regs (again : Again q l s t) (old : ModeZero l s)
    (root : s.getReg .x4 = s.getReg .x6) : ModeZero l t ∧ AtSeek t l 1 := by
  have snap := again.done.snapshot
  have seek : (parent l).seek = seekPC l := by cases l <;> rfl
  have mode : (regs s).pass = 0 := old.mode
  have go : t.pc = seekPC l := by rw [again.next.pc,if_pos mode,seek]
  have frame : t.getReg .x4 = 0x92040 :=
    (congrArg Snapshot.node snap).trans (root.trans old.root)
  exact ⟨⟨(congrArg Snapshot.pass snap).trans old.mode,(congrArg Snapshot.twins snap).trans old.clean,
    (congrArg Snapshot.root snap).trans old.root,(congrArg Snapshot.last snap).trans old.last,
    ⟨again.next.hash,again.next.src,again.next.len,again.next.dst,
      (congrArg Snapshot.radix snap).trans old.ports.radix⟩⟩,go,frame⟩

#print axioms Again.restored
#print axioms Again.lazy_regs
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
