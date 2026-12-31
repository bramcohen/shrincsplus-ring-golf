import SignLogCapResume2752
import SignLogCapState2752

/-! See docs/reduction/SignLogCapRestore2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Contest
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open SignerLog.Scan (Both)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {s t entry tree : MachineState} {i j : ℕ} {fs : History Place}
    {h : Hash} {mark : Mark}

theorem reenter_mem (s : MachineState) (x : Word)
    (hx : x.toNat < 4096 ∨ 4160 ≤ x.toNat) : (reenter s).getMem x = s.getMem x := by
  change (Signer.Scan.tested (Signer.Scan.resumed s) 0).getMem x = _
  exact Signer.Scan.resumed_mem s 0 x hx

theorem history_band {x : Word} (hx : SignerLog.Refusal.Region x) :
    0x58000 ≤ x.toNat ∧ x.toNat < 0x70000 := by
  rcases hx with d|d|⟨i,hi,rfl⟩
  · omega
  · omega
  · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega

theorem restored_scan (base : s.getReg .x2 = 0x18d0)
    (ix : s.getMem 0x18d0 = BitVec.ofNat 64 i)
    (paid : (s.getMem 0x18d8).toNat = j) (live : Active i j) (order : j ≤ i)
    (count : fs.length = j) (both : Both fs s) (d : Carry entry tree h mark s) :
    ScanAt entry tree h mark fs i j (reenter s) := by
  have data : Carry entry tree h mark (reenter s) :=
    d.transfer fun x hx => reenter_mem s x (by have := hx.away; omega)
  refine ⟨live,order,rfl,?_,?_,?_,?_,?_,?_,count,?_,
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
    rw [base,ix]
  · exact returned_limit (s := called (atResume s)) base paid live.1
  · rw [reenter_mem _ _ (by decide)]
    exact paid
  · exact both.frame fun x hx => reenter_mem s x (.inr (by have := history_band hx; omega))

theorem after_write (pc : s.pc = 0x1450) (base : s.getReg .x2 = 0x18d0) (hi : i ≤ 2^25)
    (ix : s.getMem 0x18d0 = BitVec.ofNat 64 i) (paid : (s.getMem 0x18d8).toNat = j)
    (order : j ≤ i) (count : fs.length = j) (both : Both fs s)
    (d : Carry entry tree h mark s) : AfterWrite (Ready entry tree h mark) i j s :=
  ⟨pc,base,hi,ix,paid,fun live => ⟨fs,restored_scan base ix paid live order count both d⟩⟩

#print axioms reenter_mem
#print axioms restored_scan
#print axioms after_write
end Alias29.U2752.LogCap
