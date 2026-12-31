import SignLogCapChildNodeRead2752
import SignLogCapChildHeaderExit2752
import SignLogCapChildSaved2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Storage and the tip case". -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Heap (Placed beginAt limitAt)
open TopSeek (word)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {s t : MachineState} {h : Height} {i : Nat}

theorem Ready.addresses (a : Ready h s t) (lo : 2 ≤ i) (hi : i < 2*h.count) :
    beginAt t i = (childLayout h).base i ∧
    limitAt t i = (childLayout h).slot i ((childLayout h).cap i) := by
  obtain ⟨u,nodes,prior,_⟩ := a.allocated
  obtain ⟨leaf,o,f⟩ := nodeFace nodes (fits h) (by omega : 1 ≤ i) hi
  have bound := (Heap.width h).2
  have face := prior.face (by omega : i < 128) f
  have pos : (0x104000 : Word) + atByte (72*rowPrior (caps h) 1 i) =
      atByte ((childLayout h).base i) := by
    change atByte 0x104000 + atByte _ = atByte (0x104000 + 72*rowPrior (caps h) 1 i)
    rw [atByte,atByte,atByte,BitVec.ofNat_add]
  rw [pos] at face
  exact nodeStart lo face

theorem Ready.placed (a : Ready h s t) : Placed (childLayout h) h t (fun _ => 0) :=
  ⟨a.inventory,fun _ lo hi => (a.addresses lo hi).1,fun _ lo hi => (a.addresses lo hi).2⟩

theorem Ready.emptyCursor (a : Ready h s t) (lo : 1 ≤ i) (hi : i < 2*h.count) :
    word t (framePtr i) 24 = 0 ∧ word t (framePtr i) 28 = 0 := by
  obtain ⟨u,nodes,prior,_⟩ := a.allocated
  have raw := (Heap.read (h := h) nodes (fits h) lo hi).2
  have bound := (Heap.width h).2
  have ptr := Lazy.frame_nat (j := i) (by omega)
  have off : (24 : Word).toNat = 24 := rfl
  have eq := prior (framePtr i+24) (by rw [BitVec.toNat_add_of_lt (by omega)]; omega)
  have zero := eq.trans raw
  change (extractWord32 (t.getMem (framePtr i+24)) 0).zeroExtend 64 = 0 ∧
    (extractWord32 (t.getMem (framePtr i+24)) 1).zeroExtend 64 = 0
  rw [zero]
  exact ⟨rfl,rfl⟩

theorem installReadback (pc : s.pc = h.entry) :
    ∃ t, Steps SignerLog.image s (h.cost+390) (h.cost+390) t ∧ Ready h s t ∧
      Placed (childLayout h) h t (fun _ => 0) ∧
      (∀ j, 1 ≤ j → j < 2*h.count → word t (framePtr j) 24 = 0 ∧ word t (framePtr j) 28 = 0) ∧
      ∀ d j : Nat, d < h.value.toNat → 2^d ≤ j → j < 2*2^d →
        t.getMem (framePtr j+32) = Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.joinHeader
          h.value.toNat d j := by
  obtain ⟨t,run,ready⟩ := install pc
  exact ⟨t,run,ready,ready.placed,fun _ => ready.emptyCursor,fun _ _ => Readback.headerAt pc run⟩

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
