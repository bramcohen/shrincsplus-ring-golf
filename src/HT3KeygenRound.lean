import HT3MarksRound

/-! Evaluate a live keygen node at the branch preceding each HASH
call. Key generation uses the same header and endpoint words as the
signer and takes only one instruction at the mark test. -/

namespace Alias29.U2752.Keygen.HT3Triple
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree LeafMark
open Signer.HT3Marks
set_option maxRecDepth 11000
set_option maxHeartbeats 1500000

variable {s t u : MachineState} {f d k n X : Nat} {x : Node} {es : List Node} {h : Hash}

structure Active (s : MachineState) (f d k : Nat) (es : List Node) (x : Node) : Prop where
  ready : Ready .keygen s f d k
  ctx : Context s f d es
  node : NodeRegs s .x13 .x14 .x15 x

def price (d k : Nat) := 22 + Retained.extra d k

theorem round (a : Active s f d k es x) (hf : f < 412) (hd : d < 22)
    (hk : k < LeafMark.last d) (h : Hash) :
    ∃ t c, Runs .keygen h s t (price d k) c 1 ∧
      Active t f d (k+1) es (advance h f d k es x) := by
  have r := a.ready
  obtain ⟨b,sb,pc,_,regs,mem⟩ := mark r.pc hf hd hk.le r.step r.stop r.ptr
  rw [if_neg hk.ne] at pc
  have ctx := a.ctx.keep (t := b) hd (regs _ (by decide)) (fun p _ => mem p)
  obtain ⟨u,_,bu,header,ru,cu,packet,_⟩ := route_packet pc hd hk
    ((regs _ (by decide)).trans r.digit) ((regs _ (by decide)).trans r.step)
    ((regs _ (by decide)).trans r.ports.input) ((regs _ (by decide)).trans r.ends) ctx
    ⟨(regs _ (by decide)).trans a.node.1,(regs _ (by decide)).trans a.node.2.1,
      (regs _ (by decide)).trans a.node.2.2⟩
  have pre : RegsPreserved Fold.changed s u := regs.trans ru (by decide) (by decide)
  have ports : Ports u := ⟨(pre _ (by decide)).trans r.ports.mode,
    (pre _ (by decide)).trans r.ports.input,(pre _ (by decide)).trans r.ports.len,
    (pre _ (by decide)).trans r.ports.output,(pre _ (by decide)).trans r.ports.radix⟩
  have bound : k < 128 := by unfold LeafMark.last at hk; split at hk <;> omega
  obtain ⟨t,ut,pc,step,rt,ct,node,_⟩ :=
    answer_packet header ports ((pre _ (by decide)).trans r.step) cu packet hd bound h
  have keep : RegsPreserved Fold.modified s t := pre.trans rt (by decide) (by decide)
  have path := LeafAll.join (LeafAll.steps (sb.trans bu)) ut
  rw [show leftCost .keygen+1+(2+Retained.extra d k)+19 = price d k by
    change 1+(2+Retained.extra d k)+19 = 22+Retained.extra d k; omega] at path
  refine ⟨t,_,path,⟨pc,⟨(keep _ (by decide)).trans r.ports.mode,
    (keep _ (by decide)).trans r.ports.input,(keep _ (by decide)).trans r.ports.len,
    (keep _ (by decide)).trans r.ports.output,(keep _ (by decide)).trans r.ports.radix⟩,
    (keep _ (by decide)).trans r.ends,?_,?_,(keep _ (by decide)).trans r.stop,?_⟩,ct,node⟩
  · rw [rt _ (by decide),pre _ (by decide),r.digit]
  · rw [step,pre _ (by decide),r.step,BitVec.ofNat_add]
    rfl
  · intro eq
    contradiction

theorem terminal (a : Active s f d (LeafMark.last d) es x)
    (hf : f < 412) (hd : d < 22) :
    ∃ t, Steps Mode.keygen.image s 10 13 t ∧ End t d x := by
  obtain ⟨u,su,pc,_,regs,_⟩ := mark a.ready.pc hf hd le_rfl
    a.ready.step a.ready.stop a.ready.ptr
  rw [if_pos rfl] at pc
  obtain ⟨t,ut,_,_,_,lo,mid,high,_⟩ := endpoint pc
    ((regs _ (by decide)).trans a.ready.digit) hd ((regs _ (by decide)).trans a.ready.ends)
  exact ⟨t,su.trans ut,lo.trans ((regs _ (by decide)).trans a.node.1),
    mid.trans ((regs _ (by decide)).trans a.node.2.1),
    high.trans ((regs _ (by decide)).trans a.node.2.2)⟩

#print axioms round
#print axioms terminal
end Alias29.U2752.Keygen.HT3Triple
