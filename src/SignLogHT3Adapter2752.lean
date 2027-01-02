import HT3FrameRead2752
import HT3FrameAddrRoundtrip
import JoinLabelWords
import HT3Launch2752
import SignLogHT3WalkHeap2752

set_option maxRecDepth 26000
set_option maxHeartbeats 2400000
namespace Alias29.U2752.HT3.Launch.Layout
open ShrincsGolf RiscvZkvm.Rv64
section
open Frames (lists limit capacity modulus w)
open Uniform2752.JoinLabel (Fits divisor)
def start : Nat → Nat
  | 0 => 0xc0000
  | j+1 => start j + 72 * capacity j

theorem last : start 824 = 0x4d7210 := by decide +kernel

theorem mono : Monotone start := by
  apply monotone_nat_of_le_succ
  intro j
  rw [start]
  exact Nat.le_add_right _ _

theorem aligned (j : Nat) : start j % 8 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [start]; omega

variable {j k : Nat}

theorem apart (lt : j < k) : start j + 32 * capacity j ≤ start k := by
  have e := mono (show j+1 ≤ k from lt)
  rw [start] at e
  omega

theorem range (hi : j < 824) :
    0xc0000 ≤ start j ∧ start j + 32 * capacity j ≤ 0x4d7210 :=
  ⟨mono (Nat.zero_le j), (apart hi).trans_eq last⟩

theorem list_word (j : Nat) : lists j = w (start j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [lists,Frames.advance,Frames.stop,Frames.output,limit,ih,start]
    rw [show start j + 72 * capacity j = start j + capacity j * 32 +
      capacity j * 32 + capacity j * 4 + capacity j * 4 by omega]
    simp only [w,BitVec.shiftLeft_eq_mul_twoPow,BitVec.ofNat_add,BitVec.ofNat_mul] <;> rfl

theorem limit_word (j : Nat) : limit j (lists j) = w (start j + 32 * capacity j) := by
  rw [limit,list_word,Nat.mul_comm 32]
  simp only [w,BitVec.shiftLeft_eq_mul_twoPow,BitVec.ofNat_add,BitVec.ofNat_mul] <;> rfl

theorem roundtrip {n : Nat} (h : n < 2^32) :
    ((w n).truncate 32).zeroExtend 64 = w n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^64 by omega),
    Nat.mod_eq_of_lt h]

theorem modulus_ok (hi : j < 412) :
    Fits (modulus j) ∧ ((w (modulus j)).truncate 32).zeroExtend 64 = divisor (modulus j) := by
  have all : ∀ i : Fin 412, 0 < modulus i.val ∧ modulus i.val ≤ 2^19 ∧
      2^64 % modulus i.val < 256 := by decide +kernel
  have ok : Fits (modulus j) := all ⟨j,hi⟩
  exact ⟨ok,roundtrip (ok.2.1.trans_lt (by decide))⟩
end
section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Frames (addr w capacity modulus)
open TopSeek (word word_eq_getWord32)
open LeafMark (Mode)
open Uniform2752.JoinLabel (Fits divisor)
variable {m : Mode} {h : Hash} {seed : BitVec 128} {ra sp : Word} {s : MachineState} {j : Nat}

def initialCount (j : Nat) := if j = 512 then 1 else 0
def initialStep (j : Nat) := if j = 256 then 1 else 0

structure Row (s : MachineState) (j : Nat) : Prop where
  first : word s (addr j) 0 = w (start j)
  finish : (extractWord32 (s.getMem (addr j)) 1).toNat = start j + 32 * initialCount j
  limit : word s (addr j) 8 = w (start j + 32 * capacity j)
  left : word s (addr j) 16 = if j < 412 then addr (2*j) else 0
  parent : word s (addr j) 20 = addr (j/2)
  step : word s (addr j) 24 = w (initialStep j)
  cursor : word s (addr j) 28 = 0
  label : j < 412 → Fits (modulus j) ∧ word s (addr j) 12 = divisor (modulus j)
  nodes : 412 ≤ j → TopHash.Span (word s (addr j) 40) 72

theorem row (r : Loaded m h seed ra sp s) (lo : 1 ≤ j) (hi : j < 824) :
    Row s j := by
  obtain ⟨_,_,u,_,_,_,_,_,_,_,_,record,par⟩ := r.trace
  obtain ⟨a,t,heap,mem⟩ := record.snapshot.init
  have fields := heap.readback j lo hi
  have base := Frames.addr_nat (j := j) (by omega)
  have off (d : Nat) (e : Word) (eq : alignToDword (w d) = e) (small : e.toNat < 64)
      (one : j ≠ 512 ∨ e.toNat ≠ 0) (two : j ≠ 256 ∨ e.toNat ≠ 24) :
      word s (addr j) d = (t.getWord32 (addr j + w d)).zeroExtend 64 := by
    have nat : (addr j + e).toNat = 0x92000 + 64*j + e.toNat := by
      rw [BitVec.toNat_add_of_lt (by omega),base]
    have ne : addr j + e ≠ addr 512 := by
      intro bad
      rw [bad,Frames.addr_nat (by decide)] at nat
      omega
    have ne' : addr j + e ≠ addr 256 + 24 := by
      intro bad
      rw [bad,show (addr 256 + 24).toNat = 0x96018 from rfl] at nat
      omega
    have same := (par.keep _ ne ne').trans (mem _ (by omega) (by omega))
    rw [← word_eq_getWord32 (p := addr j) (by omega) t d,word,word]
    unfold Frames.w at eq
    rw [eq,same]
  have low (d : Nat) (eq : alignToDword (w d) = 0) (ne : j ≠ 512) :=
    off d 0 eq (by decide) (.inl ne) (.inr (by decide))
  have mid (d : Nat) (eq : alignToDword (w d) = 24) (ne : j ≠ 256) :=
    off d 24 eq (by decide) (.inr (by decide)) (.inl ne)
  have eight (d : Nat) (eq : alignToDword (w d) = 8) :=
    off d 8 eq (by decide) (.inr (by decide)) (.inr (by decide))
  have up (d : Nat) (eq : alignToDword (w d) = 16) :=
    off d 16 eq (by decide) (.inr (by decide)) (.inr (by decide))
  have room := range hi
  constructor
  · by_cases e : j = 512
    · subst j
      rw [par.start]
      decide +kernel
    rw (config := { transparency := .default }) [low 0 rfl e,fields.start,list_word,roundtrip (by omega)]
  · by_cases e : j = 512
    · subst j
      rw (config := { transparency := .default }) [par.finish]
      decide +kernel
    have z := low 4 rfl e
    rw (config := { transparency := .default }) [fields.finish,list_word,roundtrip (by omega)] at z
    have read : (extractWord32 (s.getMem (addr j)) 1).zeroExtend 64 = w (start j) := by
      rw (config := { transparency := .default }) [word,show alignToDword (BitVec.ofNat 64 4) = 0 from rfl,BitVec.add_zero] at z
      exact z
    have value : (w (start j)).toNat = start j := by
      rw [Frames.w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have val := congrArg BitVec.toNat read
    rw [BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),value] at val
    rw [initialCount,if_neg e,Nat.mul_zero,Nat.add_zero]
    exact val
  · rw (config := { transparency := .default }) [eight 8 rfl,fields.limit,limit_word,roundtrip (by omega)]
  · rw (config := { transparency := .default }) [up 16 rfl,fields.left]
    split
    · exact Frames.addr_roundtrip (by omega)
    · rfl
  · rw (config := { transparency := .default }) [up 20 rfl,fields.parent]
    exact Frames.addr_roundtrip (by omega)
  · by_cases e : j = 256
    · subst j
      exact par.step
    rw (config := { transparency := .default }) [mid 24 rfl e,fields.step,initialStep,if_neg e] <;> rfl
  · by_cases e : j = 256
    · subst j
      exact par.cursor
    rw (config := { transparency := .default }) [mid 28 rfl e,fields.cur] <;> rfl
  · intro inner
    rw (config := { transparency := .default }) [eight 12 rfl,fields.modulus]
    exact modulus_ok inner
  · intro tip
    have small : Frames.leafNo j < 412 := by unfold Frames.leafNo; split <;> omega
    rw (config := { transparency := .default }) [off 40 40 rfl (by decide) (.inr (by decide)) (.inr (by decide)),
      fields.triple tip,roundtrip (by omega)]
    have val : (w (0x80000 + 72 * Frames.leafNo j)).toNat =
        0x80000 + 72 * Frames.leafNo j := by
      rw [Frames.w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    constructor <;> rw [val] <;> (try unfold MEMORY_BYTES) <;> omega
end
section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog.HT3Walk (Shape Heap frame cap listStart lo32)
open Frames (w capacity modulus)
open LeafMark (Mode)
variable {m : Mode} {h : Hash} {seed : BitVec 128} {ra sp : Word} {s : MachineState} {j : Nat}

theorem walkCapacity (lo : 2 ≤ j) : cap j = capacity j := by
  unfold cap capacity Uniform2752.Top.cap Uniform2752.Top.row
  split_ifs <;> first | rfl | omega

private theorem natWord {n : Nat} (small : n < 2^64) : (w n).toNat = n := by
  rw [Frames.w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

theorem walkStart (r : Loaded m h seed ra sp s) (lo : 1 ≤ j) (hi : j < 824) :
    listStart s j = start j := by
  have room := range hi
  have first := (row r lo hi).first
  rw (config := { transparency := .default }) [TopSeek.word,show alignToDword (BitVec.ofNat 64 0) = 0 from rfl,BitVec.add_zero] at first
  have read : (extractWord32 (s.getMem (frame j)) 0).zeroExtend 64 = w (start j) := first
  have eq := congrArg BitVec.toNat read
  rw [BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),natWord (by omega)] at eq
  exact eq

theorem walkShape (r : Loaded m h seed ra sp s) : Shape s modulus := by
  constructor
  · intro i lo hi
    rw [walkStart r (by omega) hi]
    exact le_trans (by decide : 0x9ee00 ≤ 0xc0000) (range hi).1
  · intro i lo hi
    rw [walkStart r (by omega) hi]
    exact aligned i
  · intro i lo hi
    rw [walkStart r (by omega) hi,walkCapacity lo]
    exact le_trans (range hi).2 (by decide)
  · intro i k lo lt hi
    rw [walkStart r (by omega) (lt.trans hi),walkStart r (by omega) hi,walkCapacity lo]
    exact apart lt
  · intro i lo hi
    have room := range hi
    have limit : lo32 s (frame i + 8) = w (start i + 32 * capacity i) :=
      (row r (by omega) hi).limit
    rw [limit,walkStart r (by omega) hi,walkCapacity lo,natWord (by omega)]
  · intro i lo hi
    exact (row r lo hi).left
  · intro i lo hi
    exact (row r (by omega) hi).parent
  · intro i lo hi
    exact (row r lo (by omega)).label hi
  · intro i lo hi
    exact (row r (by omega) hi).nodes lo

theorem walkHeap (r : Loaded m h seed ra sp s) :
    Heap s s initialCount initialStep (fun _ => 0) := by
  constructor
  · exact fun _ _ _ => rfl
  · intro i lo hi
    rw [walkStart r (by omega) hi]
    exact (row r (by omega) hi).finish
  · intro i _ _
    unfold initialCount
    split
    · subst i
      decide
    · exact Nat.zero_le _
  · intro i lo hi
    exact (row r lo (by omega)).step
  · intro i lo hi
    exact (row r lo (by omega)).cursor
  · exact fun _ _ => rfl

theorem walkRegisters (r : Loaded m h seed ra sp s) :
    s.getReg .x4 = frame 256 ∧ s.getReg .x6 = frame 1 ∧ s.getReg .x7 = 0 ∧
    TopHash.Ports s ∧ s.getReg .x2 = sp ∧ s.getReg .x26 = 0 := by
  obtain ⟨_,_,u,_,_,_,_,_,_,_,_,record,par⟩ := r.trace
  have ports := record.snapshot.ports
  refine ⟨par.frame,(par.retained .x6 (by decide)).trans record.snapshot.root,par.mode,
    ?_,r.stack,par.flag⟩
  exact ⟨(par.retained .x5 (by decide)).trans ports.mode,
    (par.retained .x10 (by decide)).trans ports.src,
    (par.retained .x11 (by decide)).trans ports.bytes,
    (par.retained .x12 (by decide)).trans ports.dst,
    (par.retained .x27 (by decide)).trans ports.radix⟩
end
end Alias29.U2752.HT3.Launch.Layout
