import SignLogHT3Loaded2752
import SignLogHT3WalkHeap2752

/-! See docs/reduction/SignLogHT3Adapter2752.md. -/
namespace Alias29.U2752.HT3.Launch.Layout
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog.HT3Walk (Shape Heap frame cap listStart listEnd lo32 hi32)
open Frames (w addr capacity modulus)
open LeafMark (Mode)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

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

end Alias29.U2752.HT3.Launch.Layout
