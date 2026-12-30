import SignLogA5MatchStored2752

/-! See SignLogA5MatchStored2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Alias29.U2752.LogHeap.Logical (Stored TwinSpec)
open HT3.Matched (old equal)
open Stores.Owner.Heap (slot_eq)
variable {h : Height} {s t u v : MachineState} {A c : ℕ → ℕ} {L : Finset (Slot h)}
  {j n i m : ℕ} {a : BitVec 256} {p q : Option ℕ}

variable {b : ℕ}

theorem halves (s : MachineState) (al : b%8 = 0) (hi : b+32 ≤ 0x800000)
    (k : ℕ) (hk : k = 16 ∨ k = 24) :
    s.getWord32 (w (b+k)) = extractWord32 (s.getMem (w b+w k)) 0 ∧
    s.getWord32 (w (b+(k+4))) = extractWord32 (s.getMem (w b+w k)) 1 := by
  have add : w b+w k = w (b+k) := by unfold w; rw [BitVec.ofNat_add]
  have one : alignToDword (w (b+k)) = w (b+k) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,small (by omega)]
    omega
  have two : alignToDword (w (b+(k+4))) = w (b+k) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,small (by omega),small (by omega)]
    omega
  rw [getWord32_eq,getWord32_eq,one,two,add,byteOffset_eq,byteOffset_eq,
    small (by omega),small (by omega),show (b+k)%8/4 = 0 by omega,
    show (b+(k+4))%8/4 = 1 by omega]
  exact ⟨rfl,rfl⟩

theorem readRecord (l : Stored s u a n m p) (pos : TopHash.slot s = w b)
    (al : b%8 = 0) (hi : b+32 ≤ 0x800000) :
    u.getWord32 (w (b+16)) = (s.getReg .x17).truncate 32 ∧
    u.getWord32 (w (b+20)) = (s.getReg .x18).truncate 32 ∧
    read u (b+24) = a.toNat % 2^120 % m ∧
    u.getWord32 (w (b+28)) = if p.isSome then 1 else 0 := by
  obtain ⟨x,y⟩ := halves u al hi 16 (.inl rfl)
  obtain ⟨z,q⟩ := halves u al hi 24 (.inr rfl)
  rw [← pos] at x y z q
  exact ⟨x.trans l.record.left,y.trans l.record.right,
    (congrArg BitVec.toNat z).trans l.record.label,q.trans l.newFlag⟩

theorem freshMatch (l : Stored s u a n m p) (r : Stored t v a n m p)
    (pos : TopHash.slot s = w b) (pos' : TopHash.slot t = w b)
    (al : b%8 = 0) (hi : b+32 ≤ 0x800000)
    (op : Operands A c j s t) (inner : j < h.count) :
    Cell A (bump c j 1) L u v j b := by
  obtain ⟨x,y,z,flag⟩ := readRecord l pos al hi
  obtain ⟨x',y',z',flag'⟩ := readRecord r pos' al hi
  have add : w b + 8 = w (b+8) := by
    change w b+w 8 = _
    unfold w
    rw [BitVec.ofNat_add]
  have more (k : ℕ) : c k ≤ bump c j 1 k := by unfold bump; split <;> omega
  refine ⟨?_,?_,z'.trans z.symm,congrArg BitVec.toNat (flag'.trans flag.symm),?_⟩
  · have one := l.record.lo
    have two := r.record.lo
    rw [pos] at one
    rw [pos'] at two
    exact two.trans one.symm
  · rw [← add]
    have one := l.record.hi
    have two := r.record.hi
    rw [pos] at one
    rw [pos'] at two
    exact two.trans one.symm
  · intro e he
    rw [Target,if_pos inner]
    rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
    · obtain ⟨i,lt,eq⟩ := op.left
      rw [op.first] at x'
      exact ⟨s.getReg .x17,⟨i,lt.trans_le (more _),eq⟩,x,x'⟩
    · obtain ⟨i,lt,eq⟩ := op.right
      rw [op.second] at y'
      rw [show b+4*1+16 = b+20 by omega]
      exact ⟨s.getReg .x18,⟨i,lt.trans_le (more _),eq⟩,y,y'⟩

#print axioms halves
#print axioms readRecord
#print axioms freshMatch
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
