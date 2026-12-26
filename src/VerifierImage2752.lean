import VerifierImageChains
import VerifierPathDigits
import VerifyDigestPaths

/-! The 2,752-byte RV64 verifier image. No start registers other
than those set by the contest loader. The data include the shared
suffix bank at the absolute addresses expected by SplitDecoder. -/

namespace Alias29.U2752.Verifier
open ShrincsGolf ShrincsGolf.Riscv
set_option autoImplicit false

def code : Code :=
  entry ++ position ++ ringDigits ++ unpack ++ ring ++ owner ++ layers ++ top ++ compareKey

def image : Image := ⟨code, data⟩

open ShrincsGolfCandidate.M167_2832.Machine.Rv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.S2795.Machine.Base
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

theorem lengths :
    [entry, position, ringDigits, unpack, ring, owner, layers, top, compareKey].map List.length =
    [74, 84, 282, 160, 231, 189, 956, 69, 79] := by decide +kernel

theorem total : image.code.length = 2124 := by
  have a := lengths
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at a
  rcases a with ⟨a,b,c,d,e,f,g,h,i⟩
  simp only [image, code, List.length_append,a,b,c,d,e,f,g,h,i]

theorem facts : image.byteSize = 114992 ∧ dataBase image = base := by
  rw [Image.byteSize, total, dataBase, show image.data = data from rfl, data_size.1]
  decide

theorem valid : image.Valid size layout := by
  have h : image.byteSize < MAX_PROGRAM_BYTES := by rw [facts.1]; decide
  exact ⟨h, layout_valid image h⟩

theorem tables (kg sg : Image) (input : ShrincsGolf.Input size .verify) :
    RankFront.Loaded (initialState (submission kg sg image) .verify input) :=
  RankFront.initial kg sg (vf := image) input valid.1 (before := before) rfl
    (by rw [before_size.2.2.2.2])

private theorem front : CodeAt image 4096#64
    (SaltReader.code 0 64 64 28 ++ (VerifyDigest.code ++ DigestGate.block)) := by
  apply CodeAt.of_append (pre := []) (post :=
    skip 1 16 0 reject ++ [lui 5 4096, sd 17 5 288] ++ position ++ ringDigits ++
      unpack ++ ring ++ owner ++ layers ++ top ++ compareKey)
  · simp only [image, code, entry, List.nil_append, List.append_assoc]
  · rfl
  · decide +kernel

/-- The actual image executes the first 68 instructions for any
input and any oracle. Its one HASH is the tag-3 query with the
signature's low 92 bits. x16 and x17 receive the validity flag and
token of the 5,713 by 75,723 gate. The next PC is the branch. -/
theorem digest (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash) :
    let r := SaltReader.salt input.2.2 0 64 64 28
    let z := initialState (submission kg sg image) .verify input
    ∃ t, DigestGate.Parsed (h (msg r input.1)) t ∧ t.pc = 0x1110 ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+68) z) =
        (evalWithAnswerFn h (Riscv.execute image fuel t)).charge 215 1 := by
  obtain ⟨s, run, codeAt⟩ := SaltReader.initial kg sg input valid.1 front
    (by decide) (by decide) (by decide)
  have same := run.mem
  have ready := VerifyDigest.Ready.of_initial kg sg input valid.1 (SaltReader.first codeAt)
    ⟨run.lo, run.hi⟩ (fun p _ _ => by rw [MachineState.getMem, same]; rfl)
  obtain ⟨post, execute⟩ := ready.execute run.steps h
  have hc := CodeAt.sub codeAt VerifyDigest.code.length DigestGate.block.length (by simp)
  rw [List.drop_left, List.take_length] at hc
  change CodeAt image (s.pc + 72) DigestGate.block at hc
  obtain ⟨steps, pc, parsed, _⟩ := DigestGate.full (post.pc.symm ▸ hc) post.dst post.digest
  refine ⟨_, parsed, ?_, ?_⟩
  · rw [pc, post.pc, run.pc, (loaded (kg := kg) (sg := sg) (vf := image) .verify input valid.1).pc]
    rfl
  · intro fuel
    have e := execute (fuel + 36)
    rw [steps.execute, evalWithAnswerFn_map, charge_charge] at e
    exact e

#print axioms lengths
#print axioms total
#print axioms facts
#print axioms valid
#print axioms tables
#print axioms digest
end Alias29.U2752.Verifier
