import VerifierLeafPacket

/-! Read back the eight words of the edited block after the first HASH
has written its answer in place at 4112. -/
namespace Alias29.U2752.Verifier.Leaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PairWrite (Ends src)
open LeafDispatch (Answer Ports Block)
open VerifyPlan (candidate)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 120000
open LeafDispatch (edited Reply)

variable {t : MachineState} {p : Packet} {a : Answer}

private theorem editWords {base : Word} (r : Ports t) (w : Nat → Word)
    (hdr : ((t.getMem 4096 <<< (24 : Nat)) >>> (24 : Nat)) + 1024#64 + 1024#64 = w 0)
    (tr : t.getMem 4104 = w 1)
    (c : t.getMem 4112 = w 2) (d : t.getMem 4120 = w 3)
    (e : t.getMem 4128 = w 4) (f : t.getMem 4136 = w 5)
    (g : 0 = w 6) (h : 0 = w 7) : Block (edited t base) w := by
  intro j hj
  rw [LeafDispatch.edit_mem r.src]
  interval_cases j
  · exact hdr
  · exact tr
  · exact c
  · exact d
  · exact e
  · exact f
  · exact g
  · exact h

theorem editBlock {base : Word} (r : Ports t)
    (hdr : t.getMem 4096 = p.input 0) (tr : t.getMem 4104 = p.input 1)
    (ans : Reply t a) : Block (edited t base) (p.again a) := by
  have tree : p.input 1 = p.again a 1 := by simp [Packet.input,Packet.again]
  exact editWords r (p.again a)
    ((congrArg (fun x : Word => ((x <<< (24 : Nat)) >>> (24 : Nat)) + 1024#64 + 1024#64)
      hdr).trans (p.header a))
    (tr.trans tree) ans.1 ans.2.1 ans.2.2.1 ans.2.2.2 rfl rfl

end Alias29.U2752.Verifier.Leaf
