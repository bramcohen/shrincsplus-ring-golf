import SignLogCapLowerPendingLinks2752
import SignLogCapLowerLayout2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
open OwnerMatched (Scanned)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1900000

variable {l : Layer} {s t u : MachineState} {a : Account} {i j n r : ℕ} {b : Word}

theorem scan_links (valid : Account.Valid l a) (bound : i < count l)
    (lt : n < capacity l i) (ptr : (s.getReg .x4).toNat < 0xc0000)
    (base : s.getReg .x16 = lists l i) (dst : s.getReg .x8 = record l i n)
    (out : Scanned b r s t n) : KeepsLinks l a s t := by
  rintro j lo hi x ⟨k,hk,rfl⟩
  have high : j < count l := by omega
  have old := hk.trans_le (valid.length j lo high)
  have ok := room_live high old (latest l j k)
  have boundX := ok.bounds high
  have sep : record l j k + 16 ≠ s.getReg .x4 := by
    intro eq
    have same := congrArg BitVec.toNat eq
    rw [ok.middle high] at same
    omega
  obtain ⟨u,found,_,after⟩ := out.scan
  rw [after _ sep]
  rcases found with ⟨_,_,mem⟩ | ⟨d,hd,_,_,_,mem⟩
  · exact mem _
  have previous : TopTwins.slot s d = record l i d := by
    rw [TopTwins.slot,base]; rfl
  rw [mem,dst,previous,if_neg (middle_ne_tag high bound old lt),
    if_neg (middle_ne_tag high bound old (hd.trans lt))]

#print axioms scan_links
end Alias29.U2752.LogHeap.Meter
