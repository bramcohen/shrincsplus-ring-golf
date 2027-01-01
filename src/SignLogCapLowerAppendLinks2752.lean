import SignLogCapLowerGrow2752
import SignLogCapLowerTag2752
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

theorem Room.off_head (r : Room l k x) (hi : k < count l) (row : j = 2 ∨ j = 3)
    (i : Fin 128) : x+16 ≠ alignToDword (head l j i) := by
  have hj := (wide l row).1
  intro e
  have same := congrArg BitVec.toNat e
  rw [r.middle hi,alignToDword_toNat] at same
  rcases lt_trichotomy k j with lt|rfl|gt
  · have edge := monotone (show k+1 ≤ j from lt) hj.le
    rw [list_step hi] at edge
    rw [head_num hj] at same
    have := r.hi
    omega
  · rw [head_num hi] at same
    have := r.hi
    omega
  · have edge := monotone (show j+1 ≤ k from gt) hi.le
    have := (head_span (l := l) row i).2
    have := r.lo
    omega

theorem Resident.off_end (b : Resident l j n s ps ends) (i : Fin 128)
    (hi : k < count l) (size : a.len k ≤ capacity l k) (hx : Occupied l a k x) :
    x+16 ≠ alignToDword (ends i) := by
  rcases (b.bank.chain i).end_cases with eq|⟨y,hy,eq⟩
  · rw [eq]
    exact (room_live hi size hx).off_head hi b.row i
  have liveY := b.bank.used i y hy
  have ok := room_live b.valid b.size liveY
  have tag : alignToDword (y+28) = y+24 := by
    apply BitVec.eq_of_toNat_eq
    have := ok.bounds b.valid
    have := ok.align
    rw [alignToDword_toNat,ok.link b.valid,BitVec.toNat_add_of_lt (by
      change y.toNat + 24 < 2^64; omega)]
    change _ = y.toNat + 24
    omega
  rw [eq,tag]
  obtain ⟨r,hr,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := liveY
  exact middle_ne_tag hi b.valid (hr.trans_le size) (hv.trans_le b.size)

theorem Forest.after_append (f : Forest l a s) (b : Resident l j n s ps ends)
    (i : Fin 128) (v : BitVec 32) (write : u.mem = (s.setWord32 (ends i) v).mem)
    (out : OwnerMatched.Written (seekPC l) (matched l) u t)
    (low : (u.getReg .x4).toNat < 0xc0000) : Forest l a t := by
  refine f.move ?_ f.valid rfl
  intro k lo hi x hx
  have high : k < count l := by omega
  have len := f.valid.length _ lo high
  have ok := room_live high len hx
  have ne : x+16 ≠ u.getReg .x4 := by
    intro e
    rw [← e,ok.middle high] at low
    have := ok.bounds high
    omega
  rw [out.mem,if_neg ne]
  have e : u.getMem (x+16) = (s.setWord32 (ends i) v).getMem (x+16) := congrFun write _
  rw [e,WordMem.setWord32_eq]
  exact MachineState.getMem_setMem_ne (b.off_end i high len hx)

#print axioms Forest.after_append
end Alias29.U2752.LogHeap.Meter
