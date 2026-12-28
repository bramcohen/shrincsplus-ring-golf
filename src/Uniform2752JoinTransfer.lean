import Uniform2752JoinOutside

/-! One descending heap step, including the branch at the root. -/

namespace Alias29.U2752.JoinNode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (read w small Valid)
open JoinBand (Band)
open TopBatch.Next (Layout)
open JoinAction (slots Located)
open JoinPick (Resident)
open JoinRecover (Child)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (read_word)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

structure Transfer (s t : MachineState) (b : Word) (x a d cap : Nat) : Prop where
  pc : t.pc = (if w (x-64) = t.getReg .x6 then
    TopSeek.loc b (LowerSeek.matchedIndex b+79) else b)
  cursor : t.getReg .x4 = w (x-64)
  mode : w (x-64) ≠ t.getReg .x6 → t.getReg .x7 = 1
  root : t.getReg .x6 = s.getReg .x6
  control : t.getReg .x3 = s.getReg .x3
  stack : t.getReg .x2 = s.getReg .x2
  ports : TopHash.Ports t
  tree : t.getMem 0x2008 = s.getMem 0x2008
  outside : Outside s t x a (d+8*cap)

variable {g : TopBatch.Next.Layout} {s t u : MachineState} {p k blocks cycles : Nat}
  {q : Hash} {b : Word} {ys : TopBatch.Items}

theorem Transfer.internal (pre : Pre g p k s) (ports : TopHash.Ports s)
    (keep : JoinPick.Stable s u g.a g.cap)
    (done : OwnerLoop.Batch q b (LowerSeek.matchedIndex b) g p k u t ys blocks cycles) :
    Transfer s t b g.f g.a g.d g.cap := by
  have reg := done.regs
  have old := keep.regs
  refine ⟨done.pc,done.cursor,fun ne => done.mode.trans (if_neg ne),
    (reg _ (by decide)).trans (old _ (by decide)),(reg _ (by decide)).trans (old _ (by decide)),
    (reg _ (by decide)).trans (old _ (by decide)),
    ⟨(reg _ (by decide)).trans ((old _ (by decide)).trans ports.mode),
      (reg _ (by decide)).trans ((old _ (by decide)).trans ports.src),
      (reg _ (by decide)).trans ((old _ (by decide)).trans ports.bytes),
      (reg _ (by decide)).trans ((old _ (by decide)).trans ports.dst),done.radix⟩,
    done.tree.trans keep.tree,?_⟩
  intro z valid lo f sep
  exact Outside.internal pre keep done z valid lo f (by omega)

#print axioms Transfer.internal
end
end Alias29.U2752.JoinNode
