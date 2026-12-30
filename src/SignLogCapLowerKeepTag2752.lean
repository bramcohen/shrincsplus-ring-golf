import SignLogCapLowerPendingBank2752
/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LogHeads (appending scanning scanPC appendPC pairPC advancePC tagPC missPC scan_call append_call)
open LogHeads.Append (parent pointer bucket Outcome)
open LogHeads.Scan (Suffix Held saved cur)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

open LowerFrames (count seekPC)
open Signer.Scan.Attached.Route.LowerCall.Tip (matched)
variable {l : Layer} {s t u : MachineState} {a : Account} {j k n : ℕ}
    {ps : Fin 128 → List Word} {ends : Fin 128 → Word} {x : Word}

theorem Resident.tag_saved (b : Resident l j n s ps ends) (i : Fin 128)
    (free : n < capacity l j) (v : BitVec 32) (write : u.mem = (s.setWord32 (ends i) v).mem)
    (out : OwnerMatched.Written (seekPC l) (matched l) u t)
    (low : (u.getReg .x4).toNat < 0xc0000) :
    pointer t (record l j n + 24) = pointer s (record l j n + 24) := by
  have ok := room_live b.valid free (latest l j n)
  have bound := ok.bounds b.valid
  have num : (record l j n + 24).toNat = (record l j n).toNat + 24 := by
    exact BitVec.toNat_add_of_lt (by change (record l j n).toNat + 24 < 2^64; omega)
  have gap : (alignToDword (ends i)).toNat < (record l j n).toNat ∨
      (record l j n).toNat + 32 ≤ (alignToDword (ends i)).toNat := by
    rcases (b.bank.chain i).end_cases with eq|⟨y,hy,eq⟩
    · rw [eq]; exact ok.head_gap b.valid b.row i
    have h := b.bank.used i y hy
    have old := room_live b.valid b.size h
    rw [eq,alignToDword_toNat,old.link b.valid]
    obtain ⟨r,lt,rfl⟩ := h
    rw [record_num b.valid (lt.trans free).le,record_num b.valid free.le]
    omega
  let z := alignToDword (record l j n + 24)
  have size : z.toNat = (record l j n).toNat + 24 := by
    have := ok.align
    unfold z
    rw [alignToDword_toNat,num]
    omega
  have ne : z ≠ u.getReg .x4 := by intro e; rw [← e] at low; omega
  have apart : z ≠ alignToDword (ends i) := by intro e; rw [e] at size; omega
  have same : t.getMem z = s.getMem z := by
    rw [out.mem,if_neg ne]
    have h : u.getMem z = (s.setWord32 (ends i) v).getMem z := congrFun write _
    rw [h,WordMem.setWord32_eq]
    exact MachineState.getMem_setMem_ne apart
  rw [pointer,pointer,WordMem.getWord32_eq,WordMem.getWord32_eq,same]

#print axioms Resident.tag_saved
end Alias29.U2752.LogHeap.Meter
