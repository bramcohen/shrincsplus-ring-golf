import SignLogCapLowerEffect2752
import SignLogCapLowerTable2752
import SignRouteOfferLoop

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Transfer Safe)
open LowerFrames (addr addr_nat count count_le base)
open OwnerMatched.Meter (Effect)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {l : Layer} {s t : MachineState} {j n : Nat}

theorem protected_save (e : Effect l s t) (hi : j < count l)
    (ptr : s.getReg .x4 = addr j) (st : TopHash.start s = lists l j)
    (fin : TopHash.slot s = record l j n) (lt : n < capacity l j) :
    Transfer s t ∧ t.getMem 0x18f8 = s.getMem 0x18f8 := by
  have upper := hi.trans_le (count_le l)
  have loc : 0x92000 ≤ (s.getReg .x4).toNat ∧ (s.getReg .x4).toNat < 0xb2000 := by
    rw [ptr,addr_nat upper.le,base]
    omega
  have lo : 0xc0000 ≤ (TopHash.start s).toNat := by rw [st]; exact (list_span hi.le).1
  have endOk : (TopHash.slot s).toNat + 32 ≤ 0xfcf000 := by
    rw [fin]; exact ((room_live hi lt (latest l j n)).bounds hi).2
  have keep (x : Word) (hx : Safe x ∨ x = 0xb2000 ∨ x = 0xb2010 ∨ x = 0x18f8) :
      t.getMem x = s.getMem x := by
    have range : x.toNat < 0x2000 ∨ (0x10000 ≤ x.toNat ∧ x.toNat < 0x80000) ∨
        (0xb2000 ≤ x.toNat ∧ x.toNat < 0xc0000) ∨ 0xff6000 ≤ x.toNat := by
      rcases hx with ok | rfl | rfl | rfl
      · unfold Safe at ok; omega
      all_goals decide
    exact e.mem x (by omega) (by intro eq; rw [eq] at range; omega) (by omega)
  exact ⟨⟨e.regs _ (by decide),keep _ (.inr (.inl rfl)),keep _ (.inr (.inr (.inl rfl))),
    fun x hx => keep x (.inl hx)⟩,keep _ (.inr (.inr (.inr rfl)))⟩

#print axioms protected_save
end Alias29.U2752.LogHeap.Meter
