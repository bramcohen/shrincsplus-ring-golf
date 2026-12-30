import SignLogHeadTail2752
import SignLogOwnerPairedScan2752

/-! A partner scan preserves the unvisited suffix and selects its head.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.LogHeads.Append (Chain)
open Alias29.U2752.LogHeads.Scan (selected cur)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Entry)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {s t u v : MachineState} {p q a : Word} {xs : List Word}

theorem record_link (e : Entry p) : 0x104000 ≤ (p+28).toNat ∧ (p+28).toNat < 2^32 := by
  obtain ⟨lo,hi,_⟩ := e
  have n : (28 : Word).toNat = 28 := rfl
  rw [BitVec.toNat_add_of_lt (by omega)]
  constructor <;> omega

theorem scan_suffix (ready : LogHeads.Scan.Ready s) (out : LogHeads.Scan.Result s u)
    (chain : Chain s (selected s) (p::xs) q) (used : ∀ x ∈ p::xs, Entry x)
    (low : (cur s).toNat < 0x104000) :
    selected u = p+28 ∧ Chain u (selected u) xs q := by
  have sep (x : Word) (hx : x ∈ p::xs) : cur s ≠ x+28 := by
    have high := (record_link (used x hx)).1
    intro eq
    rw [eq] at low
    omega
  obtain ⟨high,fit⟩ := record_link (used p (by simp))
  have nz : p+28 ≠ 0 := by
    intro eq
    rw [eq] at high
    exact absurd high (by decide)
  have fits : ((p+28).truncate 32).zeroExtend 64 = p+28 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,
      BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_setWidth,Nat.mod_eq_of_lt fit]
  exact (LogHeads.Scan.tail ready chain out sep fits nz).2

#print axioms record_link
#print axioms scan_suffix
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
