import SignLogCapLowerRows2752
import SignStoreOwnerTree

/-! See docs/reduction/LogCapOwnerStart2752.md. -/
namespace Alias29.U2752.LogCap.OwnerStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog.Refusal (Row Region)
open SignerLog.Scan (Both SavedFor)
open Signer.Scan.Stores.Owner (Height)
open Signer.Scan.Attached.Route (Ring)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

def saved (x : Word) : Prop :=
  StableWord x ∨ Region x ∨ x = 0x18d0 ∨ x = 0x18d8 ∨ x = 4320

def row : Height → Row
  | .four => .owner4
  | .five => .owner5
  | .six => .owner6

structure Retry (z tree : MachineState) (h : Hash) (mark : Mark) (fs : History Place)
    (i j : ℕ) (p : Place) (s : MachineState) : Prop where
  live : Active i j
  order : j ≤ i
  ix : s.getMem 0x18d0 = BitVec.ofNat 64 (i+1)
  paid : (s.getMem 0x18d8).toNat = j+1
  len : fs.length = j
  both : Both fs s
  carry : Carry z tree h mark s
  pos : SavedFor s p .owner

variable {z tree old dec s t : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place}

theorem from_ring (a : ScanAt z tree h mark fs i j old)
    (r : Ring extra old dec p (2^25-(i+1)) (26-(j+1)) s) (tab : HasCounts s) :
    Retry z tree h mark fs i j p s := by
  have live := a.live
  unfold Active at live
  refine ⟨a.live,a.order,?_,?_,a.length,?_,?_,?_⟩
  · have ix := r.index (by omega)
    rw [show 2^25 - (2^25-(i+1)) = i+1 by omega] at ix
    exact ix
  · have := r.paid
    omega
  · apply a.both.frame
    rintro x (first|second|log)
    · exact r.keep x (.inr (.inl first))
    · exact r.keep x (.inr (.inr second))
    · exact r.extra x (.inr log)
  · apply a.carry.of_counts tab
    rintro x (retry|other)
    · exact r.keep x (.inl retry)
    · exact r.extra x (.inl other)
  · exact (congrArg BitVec.toNat (r.fields 4320 (.inl (by decide)))).trans
      (SignerLog.Scan.packed_pos r.coords)

theorem Retry.move (a : Retry z tree h mark fs i j p s)
    (keep : ∀ x, saved x → t.getMem x = s.getMem x) : Retry z tree h mark fs i j p t := by
  refine ⟨a.live,a.order,(keep _ (.inr (.inr (.inl rfl)))).trans a.ix,?_,a.len,
    a.both.frame (fun x hx => keep x (.inr (.inl hx))),
    a.carry.transfer (fun x hx => keep x (.inl hx)),?_⟩
  · rw [keep _ (.inr (.inr (.inr (.inl rfl)))),a.paid]
  · exact (congrArg BitVec.toNat (keep 4320 (.inr (.inr (.inr (.inr rfl)))))).trans a.pos

theorem Retry.back (a : Retry z tree h mark fs i j p s) {d : Height}
    (pc : s.pc = d.link) (stack : s.getReg .x2 = 0x18d0) :
    Back z tree h mark fs i j p (row d) s :=
  ⟨by cases d <;> exact pc,stack,a.live,a.order,a.ix,a.paid,a.len,a.both,a.carry,
    by cases d <;> exact a.pos⟩

#print axioms from_ring
#print axioms Retry.move
#print axioms Retry.back
end Alias29.U2752.LogCap.OwnerStart
