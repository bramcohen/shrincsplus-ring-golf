import VerifierExtractStore
import VerifierDescriptors2752

/-! One fixed iteration. Start at the divide instruction, use the actual
descriptor in memory, and execute the BLTU after all four stores. -/
namespace Alias29.U2752.Verifier.FixedLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Combine (slot fixedWidth)
open FirstDivide (Active nextIndex instructions cycles)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 25000

def radix (i : Nat) := (fixed (i+1)).getD 0 0
def startBit (i : Nat) := (fixed (i+1)).getD 1 0
def stride (i : Nat) := ((List.range i).map radix).prod
def dividend (b : Bytes 2752) (i : Nat) := b.toNat / 256^2549 / stride i
def tail (i : Nat) := Extract.tailCost (startBit i) (fixedWidth i)

theorem advance (b : Bytes 2752) (i : Nat) :
    dividend b i / radix i = dividend b (i+1) := by
  rw [dividend, dividend, Nat.div_div_eq_div_mul, stride, stride, List.range_succ,
    List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]

/-- The next descriptor and output slot are both numbered i.
At i = 143 both pointers are one past their respective tables. -/
structure Cursor (s : MachineState) (input : ShrincsGolf.Input size .verify)
    (i m : Nat) : Prop where
  pc : s.pc = if i < 143 then 5936 else 6192
  descriptor : s.getReg .x12 = slot descriptors i
  out : s.getReg .x13 = slot 0x2000 i
  limit : s.getReg .x14 = slot 0x2000 143
  active : Active s m (dividend input.2.2 i)
  tables : Descriptors.Tables s
  inputs : readInputs .verify s = input

def Output (s : MachineState) (b : Bytes 2752) (i : Nat) :=
  Combine.record s (slot 0x2000 i) = Extract.decoded b (radix i) (startBit i)
    (fixedWidth i) (stride i) ∧ s.getMem (slot 0x2000 i + 24) = 0

/-- Only a single output slot and the high-strip buffer can change. -/
def Saved (s t : MachineState) (i : Nat) :=
  ∀ p : Word, (p.toNat < 0x2000 + 32*i ∨ 0x2000 + 32*i + 32 ≤ p.toNat) →
    (p.toNat < 0x6000 ∨ 0x60cc ≤ p.toNat) → t.getMem p = s.getMem p

variable {s u t : MachineState} {input : ShrincsGolf.Input size .verify} {i m : Nat}

theorem address (i : Nat) (hi : i < 143) :
    (slot 0x2000 i).toNat = 0x2000 + 32*i :=
  bv_ofNat_toNat_of_lt (by omega)

private theorem next (a i : Nat) : slot a i + 32 = slot a (i+1) := by
  rw [slot, slot, Nat.mul_succ, ← Nat.add_assoc, BitVec.ofNat_add _ 32]
  rfl

private theorem bounds (h : i < 143) :
    radix i ≤ 2^28 ∧ fixedWidth i ≤ 128 ∧ startBit i + fixedWidth i ≤ 8*2549 := by
  obtain ⟨_, r, w, fit⟩ := (Descriptors.fixed_bounds ⟨i,h⟩).1
  exact ⟨r, by unfold Combine.Width at w; change fixedWidth i = 0 ∨ fixedWidth i = 62 ∨
    64 < fixedWidth i ∧ fixedWidth i < 128 at w; omega, fit⟩

private theorem ready (h : i < 143) (a : Cursor s input i m)
    (d : FirstDivide.Divided s u m (radix i) (dividend input.2.2 i))
    (ptr : u.getReg .x12 = slot descriptors i) (tab : Descriptors.Tables u) :
    Extract.Ready u input.2.2 (radix i) (startBit i) (fixedWidth i) (stride i) := by
  have recd := tab.field ⟨i,h⟩
  unfold Descriptors.Fixed at recd
  obtain ⟨_, p, w, m⟩ := (Descriptors.fixed_location ⟨i,h⟩).loads
  obtain ⟨rad, width, fit⟩ := bounds h
  have live : readInputs .verify u = input :=
    VerifyDigest.retain a.inputs (fun x _ hi => d.frame x (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> rw [ptr]
    · exact p
    · exact w
    · exact m
  · rw [← live]; rfl
  · unfold ExtractRun.aW
    rw [ptr]
    exact (congrArg BitVec.toNat recd.start).trans
      (bv_ofNat_toNat_of_lt (show startBit i < 2^64 by omega))
  · rw [ptr, recd.width]
    exact bv_ofNat_toNat_of_lt (show fixedWidth i < 2^64 by omega)
  · rw [d.digit]
    exact bv_ofNat_toNat_of_lt (Nat.lt_of_lt_of_le
      (Nat.mod_lt _ (Descriptors.fixed_bounds ⟨i,h⟩).1.1) (by omega))

/-- Exact steps, cycles, record and remaining active span for every
fixed field, including a zero-width nonce and the final back edge. -/
theorem Cursor.step (a : Cursor s input i m) (h : i < 143) :
    let q := dividend input.2.2 (i+1)
    ∃ t, Steps image s (instructions m q + tail i) (cycles m q + tail i) t ∧
      Cursor t input (i+1) (nextIndex m q) ∧ Output t input.2.2 i ∧ Saved s t i ∧
      (t.getReg .x26 = 0 ↔ q = 0) := by
  have pc : s.pc = 5936 := by rw [a.pc, if_pos h]
  obtain ⟨u, divide, d, ptr, tab⟩ := a.tables.divide ⟨i,h⟩ pc a.active a.descriptor
  have out := (d.regs .x13 (by decide)).trans a.out
  have lim := (d.regs .x14 (by decide)).trans a.limit
  obtain ⟨t, store, post, back⟩ := Extract.fixed_step ⟨i,h⟩ d.pc (ready h a d ptr tab)
    (bounds h).2 out lim
  have keep : Saved s t i := by
    intro p outside high
    exact (post.frame _ (by rw [out, address i h]; exact outside)).trans (d.frame p high)
  have room : (u.getReg .x13).toNat + 32 ≤ 0x6000 := by rw [out, address i h]; omega
  have recd := tab.field ⟨i,h⟩
  unfold Descriptors.Fixed at recd
  dsimp only
  rw [← advance input.2.2 i]
  refine ⟨t, divide.trans store, ⟨back, ?_, ?_, (post.regs _ (by decide)).trans lim,
    ?_, ?_, ?_⟩, ⟨?_, ?_⟩, keep, ?_⟩
  · rw [post.descriptor, ptr, next]
  · rw [post.output, out, next]
  · rw [← advance input.2.2 i]
    exact post.active room d.active
  · apply a.tables.keep
    intro p lo _
    unfold descriptors base at lo
    exact keep p (by omega) (by omega)
  · exact VerifyDigest.retain a.inputs (fun p _ hi => keep p (by omega) (by omega))
  · exact out ▸ post.record
  · rw [← out, post.modulus, ptr, recd.modulus, (Descriptors.fixed_bounds ⟨i,h⟩).2]
    rfl
  · rw [post.regs _ (by decide)]
    exact d.zero

end Alias29.U2752.Verifier.FixedLoop
