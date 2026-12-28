import Uniform2752JoinReturned

/-! Memory outside one producer's frame and allocation survives its run. -/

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

def Outside (s t : MachineState) (x a b : Nat) :=
  ∀ z, Valid z → (z+4 ≤ 0x2000 ∨ 0x2060 ≤ z) → (z+4 ≤ x ∨ x+64 ≤ z) →
    (z+4 ≤ a ∨ b ≤ z) → read t z = read s z

variable {s t u : MachineState} {x a b p k : Nat} {g : TopBatch.Next.Layout}

theorem Outside.trans (st : Outside s t x a b) (tu : Outside t u x a b) : Outside s u x a b :=
  fun z v lo f d => (tu z v lo f d).trans (st z v lo f d)

theorem Outside.band {i j : Nat} (h : Outside s t x a b) (lo : 0x2060 ≤ i)
    (frame : j ≤ x ∨ x+64 ≤ i) (mem : j ≤ a ∨ b ≤ i) : Band s t i j :=
  fun z l r v => h z v (by omega) (by omega) (by omega)

theorem Outside.internal {q : Hash} {i blocks cycles : Nat} {pc : Word} {ys : TopBatch.Items}
    (pre : Pre g p k s) (keep : JoinPick.Stable s u g.a g.cap)
    (done : OwnerLoop.Batch q pc i g p k u t ys blocks cycles) :
    Outside s t g.f g.a (g.d+4*g.cap) := by
  intro z valid lo f d
  exact (done.unchanged z valid lo (by omega) (by omega) (by omega)
    (by omega)).trans (pre.preserve keep z valid lo (by omega) d)

#print axioms Outside.internal
end
end Alias29.U2752.JoinNode
