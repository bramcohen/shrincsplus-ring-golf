import SignLogCapLowerAppendLinks2752
import SignLogCapLowerFields2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
open OwnerMatched.Meter (pending fields)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1900000

open LogHeads.Append (pointer)
variable {l : Layer} {s t : MachineState} {a : Account} {i j n : ℕ}
    {ps : Fin 128 → List Word} {ends : Fin 128 → Word}

theorem Room.head_gap {x : Word} (r : Room l i x) (hi : i < count l)
    (row : j = 2 ∨ j = 3) (k : Fin 128) :
    (alignToDword (head l j k)).toNat < x.toNat ∨
    x.toNat + 32 ≤ (alignToDword (head l j k)).toNat := by
  have hj := (wide l row).1
  rw [alignToDword_toNat]
  rcases lt_trichotomy i j with lt|rfl|gt
  · have edge := monotone (show i+1 ≤ j from lt) hj.le
    rw [list_step hi] at edge
    rw [head_num hj]
    have := r.hi
    have := r.align
    omega
  · rw [head_num hi]
    have := r.hi
    have := r.align
    omega
  · have edge := monotone (show j+1 ≤ i from gt) hi.le
    have := (head_span (l := l) row k).2
    have := r.lo
    omega

theorem Resident.pending (bank : Resident l j (a.len j) s ps ends)
    (hi : i < count l) (free : a.len i < capacity l i)
    (pos : TopHash.slot s = record l i (a.len i)) (space : TopHash.Space s) :
    Resident l j (a.len j) (OwnerMatched.Meter.pending l s) ps ends := by
  have keep (x : Word) (gap : (alignToDword x).toNat < (record l i (a.len i)).toNat ∨
      (record l i (a.len i)).toNat + 32 ≤ (alignToDword x).toNat) :
      pointer (OwnerMatched.Meter.pending l s) x = pointer s x := by
    rw [pointer,pointer,getWord32_eq,getWord32_eq,OwnerMatched.Meter.away l space _ (pos.symm ▸ gap)]
  refine ⟨bank.row,bank.size,bank.bank.frame ?_ ?_,bank.len⟩
  · exact fun k => keep _ ((room_live hi free (latest l i _)).head_gap hi bank.row k)
  rintro x ⟨n,lt,rfl⟩
  apply keep
  have ok := room_live bank.valid bank.size ⟨n,lt,(rfl : record l j n = _)⟩
  have gap := record_gap bank.valid hi (lt.trans_le bank.size) free (by
    by_cases eq : j = i
    · subst j; exact .inr lt.ne
    exact .inl eq)
  rw [alignToDword_toNat,ok.link bank.valid]
  omega

#print axioms Resident.pending
end Alias29.U2752.LogHeap.Meter
