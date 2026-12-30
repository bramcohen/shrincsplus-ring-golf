import SignLogCapMenuKey2752
import SignMenuParameters2752

/-! See SignLogCapChildMenu2752.md, "Cache and packet". The menu clear
covers 128 slots for each installed owner. Its tail is unconstrained. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores
open Signer.Scan.Stores.Owner (Height)
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem Key.flagSlot (k : Key) :
    ∃ j < 128, k.addr + 56 = Menu.flag (128*k.owner+j) := by
  have bounds : 128*k.owner ≤ k.number ∧ k.number < 128*k.owner+128 := by
    cases k <;> simp only [Key.owner,Key.number] <;> omega
  refine ⟨k.number - 128*k.owner,by omega,?_⟩
  rw [Nat.add_sub_of_le bounds.1, Menu.flag]
  have eq : k.addr = Menu.ptr k.number := by
    apply BitVec.eq_of_toNat_eq
    rw [Menu.ptr,atByte,BitVec.toNat_ofNat,← k.addr_nat,Nat.mod_eq_of_lt (BitVec.isLt _)]
  rw [eq]

theorem cacheAtSeek {h : Height} {s t : MachineState} (a : Menu.AtSeek h s t)
    (depth : t.getMem 4376 = h.value) (q : Hash) : CacheOK q t t := by
  apply emptyCache
  intro key act
  rw [Key.active,depth] at act
  obtain ⟨j,hj,eq⟩ := key.flagSlot
  rw [eq]
  exact a.clear key.owner act j hj

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
