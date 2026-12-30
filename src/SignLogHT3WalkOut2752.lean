import HT3LaunchSigner2752
import HT3LaunchBound2752
import SignLogHT3Adapter2752

/-! See docs/reduction/SignLogHT3WalkOut2752.md. -/
namespace Alias29.U2752.HT3.Launch.First
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog.HT3Walk (Written frame listStart cap)
open TopBatch (read w)
open Layout (start walkStart walkCapacity)
open Frames (addr capacity lists)
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {sk : SecretKey} {h : Hash} {r : MachineState} {j k : Nat}

private theorem room (hi : j < 824) : start j + 72 * capacity j ≤ 0x4d7210 := by
  have e := (Layout.mono (show j+1 ≤ 824 from hi)).trans_eq Layout.last
  rwa [start] at e

theorem listLow (a : First sk h r) (lo : 2 ≤ j) (hi : j < 824) :
    0xc0000 ≤ listStart r j := by
  rw [walkStart a (by omega) hi]
  exact (Layout.range hi).1

theorem listTop (a : First sk h r) (lo : 2 ≤ j) (hi : j < 824) :
    listStart r j + 72 * cap j ≤ 2^24 := by
  rw [walkStart a (by omega) hi,walkCapacity lo]
  exact (room hi).trans (by decide)

theorem listApart (a : First sk h r) (lo : 2 ≤ j) (lt : j < k) (hi : k < 824) :
    listStart r j + 72 * cap j ≤ listStart r k := by
  rw [walkStart a (by omega) (lt.trans hi),walkCapacity lo,walkStart a (by omega) hi]
  have e := Layout.mono (show j+1 ≤ k from lt)
  rwa [start] at e

theorem saved (a : First sk h r) : ¬ Written r 0xb2000 := by
  rintro (port | ⟨i,_,hi,eq⟩ | ⟨i,lo,hi,area⟩)
  · exact (by decide : ¬ (0xb2000 : Word).toNat < 0x2060) port.2
  · have e : (frame i).toNat = 0x92000 + 64*i := Frames.addr_nat (by omega)
    have small : (24 : Word).toNat = 24 := rfl
    have f : (frame i + 24).toNat = 0x92000 + 64*i + 24 := by
      rw [BitVec.toNat_add_of_lt (by omega),e]
      rfl
    have num : (0xb2000 : Word).toNat = 0xb2000 := rfl
    rcases eq with eq | eq <;> rw [eq] at num <;> omega
  · have bad := (listLow a lo hi).trans area.1
    exact (by decide : ¬ 0xc0000 ≤ (0xb2000 : Word).toNat) bad

theorem control (a : First sk h r) :
    r.getReg .x28 = frame 823 ∧ r.getReg .x3 = 0xb2000 ∧ r.getMem 0xb2000 = 0x1010 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,stored,parent⟩ := a.trace
  exact ⟨Loaded.last a,(parent.retained .x3 (by decide)).trans stored.snapshot.control,a.link⟩

private theorem outWord (i : Nat) :
    Frames.output i (lists i) = w (start i + 64 * capacity i) := by
  rw [Frames.output,Layout.limit_word,show start i + 64 * capacity i =
    start i + 32 * capacity i + capacity i * 32 by omega]
  simp only [w,Frames.w,BitVec.shiftLeft_eq_mul_twoPow,BitVec.ofNat_add,BitVec.ofNat_mul]
  rfl

private theorem stopWord (i : Nat) :
    Frames.stop i (lists i) = w (start i + 64 * capacity i + 4 * capacity i) := by
  rw [Frames.stop,outWord,Nat.mul_comm 4]
  simp only [w,Frames.w,BitVec.shiftLeft_eq_mul_twoPow,BitVec.ofNat_add,BitVec.ofNat_mul]
  rfl

private theorem narrow {n : Nat} (le : n ≤ 2^24) : ((w n).truncate 32).toNat = n := by
  rw [BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,TopBatch.small le,Nat.mod_eq_of_lt (by omega)]

theorem outs (a : First sk h r) (lo : 2 ≤ j) (hi : j < 824) :
    read r (0x92000+64*j+48) = listStart r j + 64 * cap j ∧
    read r (0x92000+64*j+52) = listStart r j + 64 * cap j ∧
    read r (0x92000+64*j+56) = listStart r j + 64 * cap j + 4 * cap j := by
  obtain ⟨u,v,heap,keep⟩ := Loaded.untouched a
  have fields := heap.readback j (by omega) hi
  have same (d : Nat) (hd : d = 48 ∨ d = 52 ∨ d = 56) :
      read r (0x92000+64*j+d) = (v.getWord32 (addr j + w d)).toNat := by
    have align : (alignToDword (w (0x92000+64*j+d))).toNat =
        0x92000+64*j+d - (0x92000+64*j+d)%8 := by
      rw [alignToDword_toNat,TopBatch.small (by omega)]
    have one : alignToDword (w (0x92000+64*j+d)) ≠ addr 512 := by
      intro eq
      rw [eq] at align
      change 0x9a000 = _ at align
      omega
    have two : alignToDword (w (0x92000+64*j+d)) ≠ addr 256 + 24 := by
      intro eq
      rw [eq] at align
      change 0x96018 = _ at align
      omega
    rw [show addr j + w d = w (0x92000+64*j+d) from (BitVec.ofNat_add ..).symm]
    unfold TopBatch.read MachineState.getWord32
    rw [keep _ (by omega) (by omega) one two]
  have bound := room hi
  rw [walkStart a (by omega) hi,walkCapacity lo,same 48 (by decide),same 52 (by decide),
    same 56 (by decide)]
  change (v.getWord32 (addr j + 48)).toNat = _ ∧ (v.getWord32 (addr j + 52)).toNat = _ ∧
    (v.getWord32 (addr j + 56)).toNat = _
  rw [fields.out,fields.used,fields.stop,outWord,stopWord,narrow (by omega),narrow (by omega)]
  exact ⟨rfl,rfl,rfl⟩

#print axioms listLow
#print axioms listTop
#print axioms listApart
#print axioms saved
#print axioms control
#print axioms outs
end Alias29.U2752.HT3.Launch.First
