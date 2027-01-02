import SignLogHT3JoinFrame2752
import SignLogHT3BatchTipStart2752

/-!
From the end of the tip phase to the join phase (docs/reduction/SignLogHT3WalkReturnPlan2752.md,
"Join phase design"). `Snap 411` with every tip at its cap, plus the first-pass join facts, is
`JAt` at the seek of frame 411.

* `Snap.toJAt` : the transfer.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

variable {b : Word} {r q s : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem Snap.toJAt (h : Snap b r M 411 c st cur q s)
    (full : ∀ j, 411 < j → j < 824 → c j = cap j) (free : ¬ Written r 0xb2000)
    (rootReg : r.getReg .x6 = frame 1) (ports : TopHash.Ports r) (jo : JoinsOk r c st cur) :
    JAt b r M b 411 c st cur q s := by
  have freeQ : ¬ Written q 0xb2000 := by
    intro hw; apply free
    rcases hw with pa | fa | ⟨j, a, b', la⟩
    · exact .inl pa
    · exact .inr (.inl fa)
    · refine .inr (.inr ⟨j, a, b', ?_⟩)
      unfold listArea at la ⊢; rw [← h.start j (by omega) b']; exact la
  refine ⟨h.pc, h.mode, h.ptr, by decide, by decide,
    ⟨h.heap.start, fun j a _ c' => h.heap.finish j a c', fun j a _ c' => h.heap.bound j a c',
      fun j a _ c' => h.heap.step j a c', fun j a _ c' => h.heap.cursor j a c', h.heap.outside⟩,
    h.shape, h.apart, h.top, h.above,
    ⟨h.outW, h.fresh, fun j a b' => by rw [full j a b']; exact h.done j a b',
      fun j a b' => ?_, fun j a b' => h.heap.bound j (by omega) b'⟩,
    fun i hi => h.regs i (jkept_kept i hi), rootReg, ports, h.start, freeQ, ?_,
    fun j a b' => (jo j a (by omega)).1, fun j a b' => (jo j a (by omega)).2.1,
    fun j a b' => (jo j a (by omega)).2.2⟩
  · have e := h.heap.finish j (by omega) b'
    have bd := h.heap.bound j (by omega) b'
    rw [e]; omega
  · rw [← h.heap.outside _ freeQ, h.link]

#print axioms Snap.toJAt

end Alias29.U2752.SignerLog.HT3Walk
