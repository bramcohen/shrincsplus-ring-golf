import VerifierPositionLoaded
import VerifierPositionSelect

/-! Loaded 2,752-byte verifier through the join at `ringDigits`. The
input to this theorem is unrestricted except for the digest test.
`Locate.rejected` covers its complement, all the way to HALT. -/
namespace Alias29.U2752.Verifier.Locate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
open Uniform2752.Digest (Accepted good)

def profileOf (a : Accepted) :=
  let p := (Uniform2752.Digest.layout a).1.1
  (if p.2.1.val < 960 then 0 else 1) + (if p.2.2.2.val < 312 then 0 else 2)

/-- State ready for the legacy ring digit code, with the mark and path
profile retained in the two adjacent scratch words. -/
structure Located (a : Accepted) (t : MachineState) : Prop where
  pc : t.pc = 4728
  base : t.getReg .x5 = 4096
  col : (t.getReg .x16).toNat = (Uniform2752.Digest.layout a).1.1.2.1.val
  row : (t.getReg .x12).toNat = (Uniform2752.Digest.layout a).1.1.2.2.2.val
  digit : (t.getReg .x13).toNat = (Uniform2752.Digest.layout a).1.1.2.2.1.val
  mark : t.getMem 4384 = t.getReg .x17
  token : (t.getReg .x17).toNat = (Uniform2752.Digest.layout a).2.val
  profile : t.getMem 4392 = BitVec.ofNat 64 (profileOf a)
  high : t.getReg .x11 = DigestGate.z a.val
  carry : (t.getReg .x15).toNat / 29 = (Uniform2752.Digest.layout a).1.2.1.val
  middle : (t.getReg .x14).toNat = (Uniform2752.Digest.layout a).1.2.2.2.2.2.val

/-- The next instruction is the start of the image's ring digit code. -/
theorem Located.next {a : Accepted} {t : MachineState} (out : Located a t) :
    CodeAt image t.pc ringDigits := by
  rw [out.pc]
  apply CodeAt.of_append (pre := entry ++ position)
    (post := unpack ++ ring ++ owner ++ layers ++ top ++ compareKey)
  · simp only [image, code, List.append_assoc]
  · decide +kernel
  · decide +kernel

/-- Additional instructions starting at 4368. The index calculation uses
six MUL, DIVU or REMU instructions, and the chosen box uses three more. -/
def count (n : ℕ) := 28 + chooseSteps n

/-- Total instructions and cycles from PC 4096 to PC 4728. -/
theorem costs (n : ℕ) :
    (68 + count n, 215 + (count n + 27)) =
      if n < 223142400 then (110, 284)
      else if n < 231329280 then (115, 289)
      else if n < 310049280 then (119, 293) else (120, 294) := by
  unfold count chooseSteps
  split_ifs <;> rfl

theorem advance {s : MachineState} {a : BitVec 256} (pc : s.pc = 4368)
    (out : DigestGate.Parsed a s) (g : good a) :
    let k := count (indexOf a)
    ∃ t, Steps image s k (k+27) t ∧ Located ⟨a,g⟩ t ∧ RegsPreserved writes s t ∧
      ∀ p : Word, p ≠ 4384 → p ≠ 4392 → t.getMem p = s.getMem p := by
  obtain ⟨u, h⟩ := proceed pc out g
  obtain ⟨t, run, result⟩ := select h.pc h.base h.ix (index_lt a)
  have saved : RegsPreserved writes s t :=
    h.regs.trans result.regs (fun _ r => r) (by simp [scratch, writes])
  obtain ⟨digit, pointEq⟩ := packet out g
  have profileEq : profile (indexOf a) = profileOf ⟨a,g⟩ := by
    rw [profile_bits (index_lt a), pointEq]
    rfl
  have col := result.col
  have row := result.row
  rw [pointEq] at col row
  refine ⟨t, ?_, ⟨result.pc, (result.regs _ (by decide)).trans h.base, col, row,
    ?_, ?_, ?_, ?_, (saved _ (by decide)).trans out.third, ?_, ?_⟩, saved, ?_⟩
  · unfold count
    rw [show 28 + chooseSteps (indexOf a) + 27 = 46 + (chooseSteps (indexOf a) + 9) by omega]
    exact h.steps.trans run
  · rw [result.regs .x13 (by decide), h.digit]
    exact digit
  · rw [result.mem, if_neg (by decide), h.mem, if_pos rfl, saved .x17 (by decide)]
  · rw [saved .x17 (by decide)]
    exact (out.packet g).1
  · rw [result.mem, if_pos rfl, profileEq]
  · rw [saved .x15 (by decide)]
    exact (out.packet g).2.1
  · rw [saved .x14 (by decide)]
    exact (out.packet g).2.2
  · intro p hp hq
    rw [result.mem, if_neg hq, h.mem, if_neg hp]

/-- The one HASH and all ordinary steps up to the first instruction of
`ringDigits`. No hypothesis on the contents of any scratch register,
the initial data, the signature, or the remaining fuel. -/
theorem accepted (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash)
    (g : good (answer h input)) :
    let z := initialState (submission kg sg image) .verify input
    let k := count (indexOf (answer h input))
    ∃ t, Located ⟨answer h input,g⟩ t ∧ Frame z (answer h input) t ∧
      readInputs .verify t = input ∧ RankFront.Loaded t ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + (68+k)) z) =
        (evalWithAnswerFn h (Riscv.execute image fuel t)).charge (215 + (k+27)) 1 := by
  obtain ⟨s, out, pc, frame, run⟩ := start kg sg input h
  obtain ⟨t, st, done, _, mem⟩ := advance pc out g
  have final := frame.keep mem
  refine ⟨t, done, final, final.inputs (loaded .verify input valid.1).inputs,
    final.tables (tables kg sg input), ?_⟩
  intro fuel
  have e := run (fuel + count (indexOf (answer h input)))
  rw [st.execute, evalWithAnswerFn_map, charge_charge] at e
  rw [Nat.add_comm 68 _, ← Nat.add_assoc]
  exact e

end Alias29.U2752.Verifier.Locate
