import SignLogLeafExecution2752
import SignLogTopCallCode
import LeafAllLogOutside
import LeafRetainedTree
import SignEntry2752

/-! The failure-log signer executes all 412 HT3 leaves. Match the
original signer's endpoint, so the output words and the retained marks
belong to that same state. The mark witnesses describe the original run. -/

namespace Alias29.U2752.SignerLog.TopLeaves
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Leaf (Run Invariant Inside body relink)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2300000

variable {s t : MachineState} {seed : BitVec 128} {sk : SecretKey} {msg : Message}

/-- The return link is arbitrary. Compare the two executions by restoring
it on both images, then identify the installed run by determinism. -/
theorem tree (pc : s.pc = 0x5e04) (zero : s.getReg .x11 = 0)
    (key : s.getMem 24 ++ s.getMem 16 = seed) (h : Hash) :
    ∃ t, Run image h s t 31165283 88986548 380723 ∧ LeafAll.Returned .sign h seed s t := by
  let a := s.setReg .x1 0
  let r := s.getReg .x1
  have here : Inside .top a := .inl (by change body .top s.pc = true; rw [pc]; decide)
  have inv : Invariant .top a := ⟨rfl,.inr here⟩
  have start : relink r a = s := by
    rw [here.active]
    apply MachineState.ext' <;> try rfl
    funext x
    cases x <;> rfl
  obtain ⟨b,run,_⟩ := LeafAll.tree (s := a) .sign pc zero key h
  have e : evalWithAnswerFn h (Riscv.execute Signer.image 31165283 a) =
      ⟨.unfinished,b,88986548,380723⟩ := by
    have z := run 0
    rw [Nat.zero_add, evaluated_execute_zero] at z
    exact z
  have stop : (evalWithAnswerFn h (Riscv.execute Signer.image 31165283 a)).exit = .unfinished := by
    rw [e]
  have port (im : Image) (which : im = image ∨ im = Signer.image) :
      Run im h s (relink r b) 31165283 88986548 380723 := by
    have q := inv.run r which stop
    rw [start,e] at q
    exact q
  obtain ⟨t,old,out⟩ := LeafAll.tree (s := s) .sign pc zero key h
  have eq : t = relink r b := Retained.Trace.unique (h := h) (s := s) (n := 31165283)
    ⟨88986548,380723,old⟩ ⟨88986548,380723,(port Signer.image (.inr rfl)).execute⟩
  exact ⟨t,eq.symm ▸ port image (.inl rfl),out⟩

/-- Keep the original signer's visit witnesses on the inner interval.
All those slots survive setup in the failure-log signer. -/
structure Marks (h : Hash) (s t : MachineState) : Prop where
  interval : ∃ v w, Steps image s 4 4 v ∧ Run image h v w 31165283 88986548 380723 ∧
    Retained.Range h v w 0 389340 31165283 ∧ Steps image w 9 9 t ∧
    ∀ i < 389340, Retained.read t i = Retained.read w i

/-- Include the call and the first packet setup. The log count is unchanged. -/
theorem ports (pc : s.pc = 0x5808) (zero : s.getReg .x11 = 0)
    (key : readBuffer s 0 32 = sk) (h : Hash) :
    ∃ t, Run image h s t 31165296 88986561 380723 ∧
      LeafAll.AtPorts .sign h (sk.extractLsb' 128 128) (s.getReg .x1) (s.getReg .x2) t ∧
      Marks h s t ∧ t.getMem 0x58200 = s.getMem 0x58200 := by
  obtain ⟨v,enter,out⟩ := top_call_code.call pc
  obtain ⟨w,run,done⟩ := tree (s := v) out.pc ((out.regs _ (by decide)).trans zero) (out.seed key) h
  have ret : w.pc = 0x5808 + 0x10 := by rw [done.pc,out.ra]; rfl
  obtain ⟨u,last,p⟩ := top_call_code.ports ret
  have z := done.saved.2.trans (out.index.trans zero)
  refine ⟨u,(run.before enter).after last,
    ⟨p.pc,(p.regs _ (by decide)).trans (done.stack.trans (out.regs _ (by decide))),
      (p.frame _ (by decide) (by decide)).trans (done.saved.1.trans out.saved),
      (p.frame _ (by decide) (by decide)).trans z,p.index.trans z,p.packet.trans z,v,w,done,p⟩,
    ⟨v,w,enter,run,Retained.tree done,last,?_⟩,?_⟩
  · intro i hi
    refine Retained.same ?_ hi
    intro x hx
    have far := hx.1
    apply p.frame <;> rintro rfl <;> exact absurd far (by decide)
  · exact (p.frame _ (by decide) (by decide)).trans
      ((done.frame _ LeafAll.outside_log).trans (out.frame _ (by decide) (by decide)))

theorem invocation (inv : Signer.Entry.Invocation sk msg s t) (h : Hash) :
    ∃ u, Run image h t u 31165296 88986561 380723 ∧
      LeafAll.AtPorts .sign h (sk.extractLsb' 128 128) 0x1010 0x18d0 u ∧
      Marks h t u ∧ u.getMem 0x58200 = 0 := by
  have key : readBuffer t 0 32 = sk := by
    apply (Pack.read_iff t 0 4 sk (by decide) (by decide)).mpr
    intro i hi
    rw [Pack.addr,Nat.zero_add]
    exact inv.inputs.key i hi
  obtain ⟨u,run,values,marks,log⟩ := ports inv.pc inv.index key h
  rw [inv.ret,inv.base] at values
  exact ⟨u,run,values,marks,log.trans (inv.zero _ (.inr (by decide)) (by decide))⟩

#print axioms tree
#print axioms ports
#print axioms invocation
end Alias29.U2752.SignerLog.TopLeaves
