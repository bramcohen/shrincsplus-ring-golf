import SignLogCapInstalled2752
import SignLogCapRestore2752

/-! The initial resume uses zero paid slots and skips the retry prelude. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Contest
open SignerLog (image)
open Uniform2752.Digest (Mark)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {s entry tree : MachineState} {h : Hash} {mark : Mark}

def firstScan (s : MachineState) := (Signer.Scan.restored (resumed s)).setPC 0x1238

theorem boot_steps (pc : s.pc = 0x11cc) (base : s.getReg .x2 = 0x18d0)
    (ix : s.getMem 0x18d0 = 0) (paid : s.getMem 0x18d8 = 0) :
    Steps image s 33 33 (firstScan s) := by
  exact resume_steps (i := 0) (j := 0) installed pc base (by decide) (by decide) ix (by rw [paid]; rfl)

theorem first_mem (s : MachineState) (x : Word)
    (hx : x.toNat < 4096 ∨ 4160 ≤ x.toNat) : (firstScan s).getMem x = s.getMem x := by
  change (Signer.Scan.tested (Signer.Scan.resumed s) 0).getMem x = _
  exact Signer.Scan.resumed_mem s 0 x hx

theorem boot_ready (base : s.getReg .x2 = 0x18d0)
    (ix : s.getMem 0x18d0 = 0) (paid : s.getMem 0x18d8 = 0)
    (both : SignerLog.Scan.Both [] s) (d : Carry entry tree h mark s) :
    Ready entry tree h mark 0 0 (firstScan s) := by
  have data : Carry entry tree h mark (firstScan s) :=
    d.transfer fun x hx => first_mem s x (by have := hx.away; omega)
  refine ⟨[],by unfold Active; decide,le_rfl,rfl,?_,?_,?_,?_,?_,?_,rfl,?_,
    ⟨base,rfl,rfl,rfl,rfl,rfl,rfl,rfl,data.table,data.tokens⟩,data⟩
  · have msg := d.saved.message
    exact ⟨rfl,msg 48 (by decide),msg 56 (by decide),msg 64 (by decide),msg 72 (by decide),rfl⟩
  · change s.getMem (s.getReg .x2 + 16) = _
    rw [base]
    exact d.saved.lo
  · change s.getMem (s.getReg .x2 + 24) = _
    rw [base]
    exact d.saved.hi
  · change s.getMem (s.getReg .x2) = _
    rw [base,ix] <;> rfl
  · exact returned_limit (j := 0) (s := called s) base (by
      change (s.getMem 0x18d8).toNat = 0
      rw [paid]
      rfl) (by decide)
  · rw [first_mem _ _ (by decide),paid] <;> rfl
  · exact both.frame fun x hx => first_mem s x (.inr (by have := history_band hx; omega))

theorem boot_cut (pc : s.pc = 0x11cc) (base : s.getReg .x2 = 0x18d0)
    (ix : s.getMem 0x18d0 = 0) (paid : s.getMem 0x18d8 = 0)
    (both : SignerLog.Scan.Both [] s) (d : Carry entry tree h mark s) :
    FixedSegment image h (Ready entry tree h mark 0 0) s 0 33 :=
  .steps (boot_steps pc base ix paid) (.next (boot_ready base ix paid both d))

#print axioms boot_ready
end Alias29.U2752.LogCap
