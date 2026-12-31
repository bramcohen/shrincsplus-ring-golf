import SignLogWalkBanks2752
import TopBatchTips2752

/-! Read the actual START, OUT and STOP fields after the lazy walk.
The two pointer arrays follow two record arrays in the 72-byte reservation. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch (Loaded)
open HT3.Launch.Layout (start mono last walkShape walkStart list_word roundtrip)
open HT3.Frames (capacity addr)
open TopBatch (read)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2300000

variable {r s t : MachineState} {h : Hash} {seed : BitVec 128} {ra sp : Word}
  {c st : Nat → Nat} {cur : Nat → Word} {j k : Nat}

def node (j : Nat) := 0x92000 + 64*j

def Pool (s : MachineState) : Prop :=
  ∀ j, 2 ≤ j → j < 824 →
    read s (node j) = start j ∧
    read s (node j+48) = start j + 64 * capacity j ∧
    read s (node j+56) = start j + 68 * capacity j

theorem allocation (hi : j < 824) :
    0xc0000 ≤ start j ∧ start j + 72 * capacity j ≤ 0x4d7210 := by
  have eq := mono (show j+1 ≤ 824 from hi)
  rw [last,start] at eq
  exact ⟨mono (Nat.zero_le j),eq⟩

theorem readAt (s : MachineState) (hi : j < 824) (k : Nat) :
    read s (node j+k) = (TopSeek.word s (addr j) k).toNat := by
  have al : (addr j).toNat % 8 = 0 := by rw [HT3.Frames.addr_nat (by omega)]; omega
  rw [TopSeek.word_eq_getWord32 al,toNat_zext32,read,TopBatch.w,BitVec.ofNat_add] <;> rfl

theorem readStart (s : MachineState) (hi : j < 824) :
    read s (node j) = listStart s j := by
  have eq := readAt s hi 0
  rw [Nat.add_zero,TopSeek.word,show alignToDword (BitVec.ofNat 64 0) = 0 from rfl,
    BitVec.add_zero,toNat_zext32] at eq
  exact eq

theorem outputWord (j : Nat) :
    HT3.Frames.output j (HT3.Frames.lists j) = HT3.Frames.w (start j + 64 * capacity j) := by
  rw [HT3.Frames.output,HT3.Launch.Layout.limit_word]
  rw [show start j + 64 * capacity j = start j + 32 * capacity j + capacity j * 32 by omega]
  simp only [HT3.Frames.w,BitVec.shiftLeft_eq_mul_twoPow,BitVec.ofNat_add,BitVec.ofNat_mul] <;> rfl

theorem stopWord (j : Nat) :
    HT3.Frames.stop j (HT3.Frames.lists j) = HT3.Frames.w (start j + 68 * capacity j) := by
  rw [HT3.Frames.stop,outputWord]
  rw [show start j + 68 * capacity j = start j + 64 * capacity j + capacity j * 4 by omega]
  simp only [HT3.Frames.w,BitVec.shiftLeft_eq_mul_twoPow,BitVec.ofNat_add,BitVec.ofNat_mul] <;> rfl

theorem Heap.pool (heap : Heap r s c st cur) (a : Loaded .sign h seed ra sp r) :
    Pool s := by
  intro i lo hi
  refine ⟨(readStart s hi).trans ((heap.start i (by omega) hi).trans
    (walkStart a (by omega) hi)),?_⟩
  have shape := walkShape a
  obtain ⟨_,_,u,_,_,_,_,_,_,_,_,record,par⟩ := a.trace
  obtain ⟨orig,v,init,mem⟩ := record.snapshot.init
  have fields := init.readback i (by omega) hi
  have bounds := (allocation hi).2
  have fixed (d : Nat) (hd : d = 48 ∨ d = 56)
      (align : alignToDword (BitVec.ofNat 64 d) = BitVec.ofNat 64 d) :
      read s (node i+d) = read v (node i+d) := by
    have nat := frame_add_nat hi d (by omega)
    have ne : frame i + BitVec.ofNat 64 d ≠ addr 512 := by
      intro bad
      rw [bad,HT3.Frames.addr_nat (by decide)] at nat
      omega
    have ne' : frame i + BitVec.ofNat 64 d ≠ addr 256 + 24 := by
      intro bad
      rw [bad,show addr 256 + 24 = (0x96018 : Word) from rfl] at nat
      change 0x96018 = 0x92000 + 64*i + d at nat
      omega
    have same := (heap.static shape (by omega : 1 ≤ i) hi d (by omega) (by omega)
      (by omega) (by omega)).trans ((par.keep _ ne ne').trans (mem _ (by omega) (by omega)))
    rw [readAt s hi,readAt v hi,TopSeek.word,TopSeek.word,align]
    change s.getMem (addr i + BitVec.ofNat 64 d) = v.getMem (addr i + BitVec.ofNat 64 d) at same
    rw [same]
  have al : (addr i).toNat % 8 = 0 := by rw [HT3.Frames.addr_nat (by omega)]; omega
  constructor
  · rw [fixed 48 (.inl rfl) rfl,readAt v hi,TopSeek.word_eq_getWord32 al]
    rw (config := { transparency := .default }) [fields.out,outputWord,roundtrip (by omega)]
    rw [HT3.Frames.w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · rw [fixed 56 (.inr rfl) rfl,readAt v hi,TopSeek.word_eq_getWord32 al]
    rw (config := { transparency := .default }) [fields.stop,stopWord,roundtrip (by omega)]
    rw [HT3.Frames.w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

#print axioms allocation
#print axioms readAt
#print axioms readStart
#print axioms outputWord
#print axioms stopWord
#print axioms Heap.pool
end Alias29.U2752.SignerLog.HT3Walk
