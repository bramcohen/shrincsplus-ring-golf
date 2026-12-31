import SignLogHeapRuleSeek2752

namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
variable {s t u : MachineState}

/-- The aligned gap after the frame array and before the first record array.
See SignLogHeadFrame2752 §1. -/
def HeadFrame (s t : MachineState) : Prop :=
  ∀ q : Word, 0xb1000 ≤ q.toNat → q.toNat + 8 ≤ 0xc0000 →
    q.toNat % 8 = 0 → t.getMem q = s.getMem q

theorem HeadFrame.of_mem (e : t.mem = s.mem) : HeadFrame s t := by
  intro q _ _ _
  simp only [MachineState.getMem,e]

theorem HeadFrame.trans (a : HeadFrame s t) (b : HeadFrame t u) : HeadFrame s u :=
  fun q lo hi al => (b q lo hi al).trans (a q lo hi al)

theorem HeadFrame.saved (p : HeadFrame s t) :
    t.getMem 0xb2000 = s.getMem 0xb2000 ∧
    t.getMem 0xb2008 = s.getMem 0xb2008 ∧
    t.getMem 0xb2010 = s.getMem 0xb2010 :=
  ⟨p 0xb2000 (by decide) (by decide) (by decide),p 0xb2008 (by decide) (by decide) (by decide),
    p 0xb2010 (by decide) (by decide) (by decide)⟩

#print axioms HeadFrame.of_mem
#print axioms HeadFrame.trans
#print axioms HeadFrame.saved

end Alias29.U2752.LogHeap.Logical
