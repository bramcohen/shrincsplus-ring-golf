import VerifierDivideSpan
import VerifierFirstDescriptor

/-! From the high-strip copy to the low-bit reader of field one.
This part requires no condition on the signature bytes. -/
namespace Alias29.U2752.Verifier.FirstDivide
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open DivideMem ImageUnpack
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 25000

def dividend (input : ShrincsGolf.Input size .verify) := input.2.2.toNat / 256^2549

/-- Trim once if the 51st quotient limb is zero. -/
theorem costs (q : Nat) :
    (instructions 50 q, cycles 50 q, nextIndex 50 q) =
      if q < 2^1600 then (467,773,49) else (465,771,50) := by
  have zero : highWord 50 q = 0 ↔ q < 2^1600 := Nat.div_eq_zero_iff_lt (by decide)
  simp only [instructions, cycles, nextIndex, trimCost, lastIndex, zero]
  split <;> rfl

theorem extract_at : CodeAt image 6004 extract :=
  CodeAt.sub CopyHigh.unpack_at 37 18 (by decide +kernel)

/-- s is at the copy entry, u at the divide entry, t at the extract
entry. The original descriptor is still live for the three loads. -/
structure AtExtract (s u t : MachineState) (input : ShrincsGolf.Input size .verify) : Prop where
  copied : CopyHigh.AtDivision s u
  divided : Divided u t 50 135 (dividend input)
  next : CodeAt image t.pc extract
  inputs : readInputs .verify t = input
  desc : Descriptor t
  pointer : t.getReg .x12 = ptr
  out : t.getReg .x13 = 0x2000
  limit : t.getReg .x14 = 0x2000 + 143*32

variable {s u t : MachineState} {input : ShrincsGolf.Input size .verify}

theorem AtExtract.frame (a : AtExtract s u t input) : Frame s t :=
  fun p hp => (a.divided.frame p hp).trans (a.copied.frame p hp)

/-- Include the top four bytes of the last doubleword. -/
theorem Divided.outside {m d x : Nat} (a : Divided u t m d x)
    (p : Word) (hp : p.toNat < 0x6000 ∨ 0x60cc ≤ p.toNat) :
    t.getByte p = u.getByte p := by
  unfold MachineState.getByte
  by_cases gap : 0x60cc ≤ p.toNat ∧ p.toNat < 0x60d0
  · have al : alignToDword p = 0x60c8 := by
      apply BitVec.eq_of_toNat_eq
      rw [alignToDword_toNat]
      change _ = 0x60c8
      omega
    rw [al]
    have upper : extractWord32 (t.getMem 0x60c8) 1 = extractWord32 (u.getMem 0x60c8) 1 :=
      a.adjacent
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have j : (byteOffset p - 4) * 8 + i < 32 := by rw [byteOffset_eq]; omega
    have h := congrArg (fun w => w.getLsbD ((byteOffset p - 4) * 8 + i)) upper
    have idx : 1 * 32 + ((byteOffset p - 4) * 8 + i) = byteOffset p * 8 + i := by
      rw [byteOffset_eq]; omega
    simp only [extractWord32, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, j,
      decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight, idx] at h
    simp only [extractByte_getLsbD, h]
  · rw [a.frame _ (by rw [alignToDword_toNat]; omega)]

theorem AtExtract.outside (a : AtExtract s u t input)
    (p : Word) (hp : p.toNat < 0x6000 ∨ 0x60cc ≤ p.toNat) :
    t.getByte p = s.getByte p :=
  (a.divided.outside p hp).trans (a.copied.outside p hp)

theorem AtExtract.regs (a : AtExtract s u t input) :
    RegsPreserved ([.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x26] ++ CopyHigh.scratch) s t := by
  apply a.copied.regs.trans a.divided.regs
  · intro i hi
    simp at hi ⊢
    tauto
  · intro i hi
    simp [changed, CopyHigh.scratch] at hi ⊢
    tauto

theorem AtExtract.limbs (a : AtExtract s u t input) :
    memLimbs t 0x6000 51 = limbsBE (2^32) 51 (dividend input / 135) :=
  a.divided.active.limbs

theorem AtExtract.digit (a : AtExtract s u t input) :
    (t.getReg .x17).toNat = dividend input % 135 := by
  rw [a.divided.digit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- The first invocation, starting from the actual state furnished
by CopyHigh.first_division. -/
theorem first (a : CopyHigh.AtDivision s u) (live : readInputs .verify s = input)
    (desc : Descriptor s) :
    let q := dividend input / 135
    ∃ t, Steps image u (instructions 50 q) (cycles 50 q) t ∧ AtExtract s u t input := by
  have buf : readBuffer s 80 2752 = input.2.2 := by rw [← live]; rfl
  have active : Active u 50 (dividend input) :=
    ⟨le_rfl, a.first, a.last, fun _ hi hj => False.elim (by omega), a.value buf⟩
  obtain ⟨t, steps, result⟩ := run (d := 135) a.pc active (by decide) (by decide)
    a.next.2.1 (a.next.2.2.trans desc.radix)
  have mem : Frame s t := fun p hp => (result.frame p hp).trans (a.frame p hp)
  refine ⟨t, steps, a, result, ?_, ?_, ?_, (result.regs _ (by decide)).trans a.descriptor,
    (result.regs _ (by decide)).trans a.out, (result.regs _ (by decide)).trans a.limit⟩
  · rw [result.pc]; exact extract_at
  · exact VerifyDigest.retain live (fun p _ hi => mem p (by omega))
  · apply desc.keep
    intro p lo _
    unfold descriptors base at lo
    exact mem p (by omega)

/-- Copy, initialize and divide, with an arbitrary remaining execution. -/
theorem execute (input : ShrincsGolf.Input size .verify) (pc : s.pc = 5856)
    (live : readInputs .verify s = input) (desc : Descriptor s) :
    let q := dividend input / 135
    ∃ u t, AtExtract s u t input ∧
      ∀ (h : Hash) (fuel : Nat), evalWithAnswerFn h
        (Riscv.execute image (fuel + (1030 + instructions 50 q)) s) =
        (evalWithAnswerFn h (Riscv.execute image fuel t)).charge (1030 + cycles 50 q) 0 := by
  obtain ⟨u, copy, a⟩ := CopyHigh.first_division pc
  obtain ⟨t, divideSteps, result⟩ := first a live desc
  refine ⟨u, t, result, ?_⟩
  intro h fuel
  rw [(copy.trans divideSteps).execute, evalWithAnswerFn_map]

end Alias29.U2752.Verifier.FirstDivide
