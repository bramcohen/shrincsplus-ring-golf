import SignLogHeapReady2752
import SignLogHeapRead2752

/-!
Frame readback after the head clear (cap-split fallout for `SignLogTipVacant2752`, which read the
frame words through `Heap.readback` when `First.heap` still gave a `Heap`).

* `Fields.transfer`: the readback `Fields l j` of a frame survives any change of memory at or above
  0xc0000, because every word it reads lies in the frame block below 0xb1000.
* `Indexed.readback`: the frame readback for an `Indexed` heap (frames, then cleared root-child
  heads), since the cleared head slots all lie at or above 0xc0000.

No hypotheses beyond those of the theorems.
-/

namespace Alias29.U2752.LogHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count count_le addr base addr_nat length)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

variable {s t v : MachineState} {j : Nat} {l : Layer}

theorem Fields.transfer (f : Fields l j v) (hi : j < count l)
    (agree : ∀ a : Word, a.toNat < 0xc0000 → t.getMem a = v.getMem a) : Fields l j t := by
  have bound := count_le l
  have at_ (c : Word) (hc : c.toNat < 64) : (addr j + c).toNat < 0xc0000 := by
    rw [BitVec.toNat_add,addr_nat (by omega)]
    unfold base
    omega
  have g (c : Word) (hc : c.toNat < 64) : t.getWord32 (addr j + c) = v.getWord32 (addr j + c) := by
    rw [WordMem.getWord32_eq,WordMem.getWord32_eq,agree]
    rw [alignToDword_toNat]
    have := at_ c hc
    omega
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13⟩ := f
  exact ⟨(g _ (by decide)).trans a1,(g _ (by decide)).trans a2,(g _ (by decide)).trans a3,
    (g _ (by decide)).trans a4,(g _ (by decide)).trans a5,(g _ (by decide)).trans a6,
    (g _ (by decide)).trans a7,(g _ (by decide)).trans a8,
    (agree _ (at_ _ (by decide))).trans a9,fun tip => (g _ (by decide)).trans (a10 tip),
    (g _ (by decide)).trans a11,(g _ (by decide)).trans a12,(g _ (by decide)).trans a13⟩

theorem Indexed.readback {p : MachineState} (idx : Indexed l p t) (j : Nat) (lo : 1 ≤ j)
    (hi : j < count l) : Fields l j t := by
  obtain ⟨v,h,c⟩ := idx.cleared
  refine (h.readback j lo hi).transfer hi fun a ha => c.other a ?_
  intro i hi'
  have away (q : Word) (lq : 0xc0000 ≤ q.toNat) (uq : q.toNat ≤ 0x200000) :
      a ≠ LogHeads.slot q i := by
    intro eq
    rw [eq,LogHeads.slot,BitVec.toNat_add,bv_ofNat_toNat_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at ha
    omega
  constructor <;> apply away <;> cases l <;> decide +kernel

end Alias29.U2752.LogHeap
