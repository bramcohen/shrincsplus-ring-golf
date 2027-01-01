import SignLogCapChildReturn2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Entry)
open HT3.Matched (Table old)
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {s t u : MachineState} {n m j : Nat} {a : BitVec 256} {b : Word}

theorem deepSame (out : OwnerMatched.Inserted b j s u a n m) (agree : Agree u t)
    (table : Table s n m) (lo : 0x101000 ≤ (s.getReg .x4).toNat)
    (valid : Entry (TopHash.slot s)) (z : Word)
    (range : z.toNat < 0x101000 ∨ 0x800000 ≤ z.toNat)
    (away : z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat) : t.getMem z = s.getMem z := by
  have count := table.count
  have before := table.before
  have hi := valid.2.1
  rw [agree.getMem]
  apply out.mem z away
  · rintro rfl; omega
  · omega
  · intro k hk eq
    have pos := table.old hk
    have v : (24 : Word).toNat = 24 := rfl
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at range
    omega

theorem deepRegions {entry : MachineState} (out : OwnerMatched.Inserted b j s u a n m)
    (agree : Agree u t) (table : Table s n m) (lo : 0x101000 ≤ (s.getReg .x4).toNat)
    (valid : Entry (TopHash.slot s)) (fr : Frozen entry s) :
    Frozen entry t ∧ ControlMemory s t ∧ Silent s t := by
  have same := deepSame out agree table lo valid
  refine ⟨?_,?_,Silent.outside (fun z hz hi => same z (by omega) (by omega))⟩
  · intro z hz
    exact (same z (by omega) (by omega)).trans (fr z hz)
  · intro z hz
    rcases hz with h|h|h|h|rfl|rfl
    all_goals apply same <;> first | decide | omega

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
