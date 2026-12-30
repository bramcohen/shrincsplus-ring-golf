import SignLogHT3Offsets2752
import HT3Launch2752

/-! See docs/reduction/SignLogHT3Loaded2752.md. -/
namespace Alias29.U2752.HT3.Launch.Layout
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Frames (addr w capacity modulus)
open TopSeek (word word_eq_getWord32)
open LeafMark (Mode)
open Uniform2752.JoinLabel (Fits divisor)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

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

end Alias29.U2752.HT3.Launch.Layout
