import VerifierEvidence
import InputLayout2752

/-! §3.4. Interpreter regression for `Verifier.Paths`, using the real
2,752-byte loader and an example program and wire. The example hashes
the message and the first 32 bytes of the buffer if its next byte is
zero, and faults on any other marker. It checks no cryptography.
These instructions and field positions are specific to this test. -/

namespace Alias29.U2752.Verifier.Example
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option exponentiation.threshold 22016

/-- LBU x8,112(zero) and BNE x8,zero,+28 guard a one-block HASH.
The two ADDIs after HASH set the successful halt mode and exit code.
The branch target is EBREAK. -/
def program : Image := ⟨[0x07004403, 0x00041e63, 0x03000513, 0x04000593,
  0x73, 0x00100293, 0x00000513, 0x73, 0x00100073], []⟩

def wire : Issued.Wire 2752 (BitVec 256) (Bytes 2752) where
  stamp salt x := x.extractLsb' 256 21760 ++ salt
  salt x := x.extractLsb' 0 256
  pack := id
  parse := some
  stamped := by
    intro t x
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change ((x.extractLsb' 256 21760 ++ t).extractLsb' 0 256).getLsbD i = _
    rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append, if_pos hi]
    simp only [hi, decide_true, Bool.true_and]
  recover _ := rfl

def ask (m : Message) (salt : BitVec 256) : Query := ⟨0, salt ++ m⟩

def covered (_ : Hash) (_ : Message) (_ : PublicKey) (buf : Bytes 2752) (_ : BitVec 256) :=
  (buf.extractLsb' 256 8).zeroExtend 64 = 0

private theorem block (s : MachineState) :
    readBuffer s 48 64 = (readBuffer s 80 2752).extractLsb' 0 256 ++ readBuffer s 48 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append, readBuffer_getLsbD s 48 64 i hi]
  split
  · rename_i h
    rw [readBuffer_getLsbD s 48 32 i h]
  · have small : i-256 < 256 := by omega
    rw [BitVec.getLsbD_extractLsb', Nat.zero_add, readBuffer_getLsbD _ 80 2752 _ (by omega)]
    simp only [small, decide_true, Bool.true_and,
      show 48+i/8 = 80+(i-256)/8 by omega, show i%8 = (i-256)%8 by omega]

def load (s : MachineState) := execInstrBr s (.LBU .x8 .x0 112)

private theorem guard {required : Prop} (s : MachineState) (h : Hash) (q : Query)
    (pc : s.pc = 4096#64) (valid : required → (s.getByte 112).zeroExtend 64 = 0) :
    Traversal program h required
      (fun p t b o => p = some q ∧ t = (load s).setPC 0x1008 ∧ b = 1 ∧ o = 5)
      (some q) s 1 7 := by
  have f1 : fetch program s = some (.base (.LBU .x8 .x0 112)) := by rw [fetch, pc]; rfl
  have step : ordinaryStep s (.base (.LBU .x8 .x0 112)) = some (load s) := by
    have ok : memoryArgumentsValid s (.LBU .x8 .x0 112) = true := by
      change accessValid 112#64 1 = true
      decide
    exact if_pos ok
  have next : (load s).pc = 0x1004 := by change s.pc + 4#64 = _; rw [pc]; rfl
  have f2 : fetch program (load s) = some (.base (.BNE .x8 .x0 28)) := by rw [fetch, next]; rfl
  have br : ordinaryStep (load s) (.base (.BNE .x8 .x0 28)) =
      some (if (s.getByte 112).zeroExtend 64 != 0 then (load s).setPC 0x1020
        else (load s).setPC 0x1008) := by
    change some (if (s.getByte 112).zeroExtend 64 != 0 then (load s).setPC ((load s).pc + signExtend13 28)
      else (load s).setPC ((load s).pc + 4#64)) = _
    rw [next]
    rfl
  by_cases ok : (s.getByte 112).zeroExtend 64 = 0
  · rw [if_neg (by simpa using ok)] at br
    have run : Steps program s 2 2 ((load s).setPC 0x1008) :=
      .step f1 step (.step f2 br (.refl _))
    exact .steps run (by decide) (.next ⟨rfl, rfl, rfl, rfl⟩)
  · rw [if_pos (by simpa using ok)] at br
    have run : Steps program s 2 2 ((load s).setPC 0x1020) :=
      .step f1 step (.step f2 br (.refl _))
    have stop : fetch program ((load s).setPC 0x1020) = some (.base .EBREAK) := by
      rw [fetch, show ((load s).setPC 0x1020).pc = 0x1020 by rfl]
      rfl
    exact .steps run (by decide) (.outside (fun good => ok (valid good))
      (.done (.closed (.fault stop (by simp) rfl)) (by decide) (by decide)))

private theorem input_eq {s t : MachineState} (mem : t.mem = s.mem)
    (src : t.getReg .x10 = 48#64) (bytes : t.getReg .x11 = 64#64) :
    hashInput t = ⟨0, readBuffer s 48 64⟩ := by
  unfold hashInput
  rw [src, bytes]
  change (⟨0, readBuffer t 48 64⟩ : Query) = _
  apply congrArg (fun v : Bytes 64 => (⟨0, v⟩ : Query))
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [readBuffer_getLsbD t _ _ _ hi, readBuffer_getLsbD s _ _ _ hi]
  simp only [MachineState.getByte, MachineState.getMem, mem]

private theorem finish {required : Prop} (s : MachineState) (h : Hash) (q : Query)
    (eq : (⟨0, readBuffer s 48 64⟩ : Query) = q)
    (mode : s.getReg .x5 = 0) (dest : s.getReg .x12 = 0) :
    Run program h required (some q) ((load s).setPC 0x1008) 1 5 := by
  subst q
  let q : Query := ⟨0, readBuffer s 48 64⟩
  let u := (load s).setPC 0x1008
  let a := execInstrBr u (.ADDI .x10 .x0 48)
  let b := execInstrBr a (.ADDI .x11 .x0 64)
  have f1 : fetch program u = some (.base (.ADDI .x10 .x0 48)) := by
    rw [fetch, show u.pc = 0x1008 by rfl]
    rfl
  have f2 : fetch program a = some (.base (.ADDI .x11 .x0 64)) := by
    rw [fetch, show a.pc = 0x100c by rfl]
    rfl
  have args : Steps program u 2 2 b := .step f1 rfl (.step f2 rfl (.refl _))
  have op : Issued.QueryAt program q b := by
    refine ⟨?_, mode, ?_, ?_⟩
    · rw [fetch, show b.pc = 0x1010 by rfl]
      rfl
    · exact hashArgumentsValid_of b 48 0 1 rfl rfl dest (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · exact input_eq (s := s) (t := b) rfl rfl rfl
  let x := writeHash b (h q)
  let y := execInstrBr x (.ADDI .x5 .x0 1)
  let z := execInstrBr y (.ADDI .x10 .x0 0)
  have f3 : fetch program x = some (.base (.ADDI .x5 .x0 1)) := by
    rw [fetch, show x.pc = 0x1014 by rfl]
    rfl
  have f4 : fetch program y = some (.base (.ADDI .x10 .x0 0)) := by
    rw [fetch, show y.pc = 0x1018 by rfl]
    rfl
  have exit : Steps program x 2 2 z := .step f3 rfl (.step f4 rfl (.refl _))
  have halt : Issued.Halt program z := by
    refine ⟨?_, rfl, rfl⟩
    rw [fetch, show z.pc = 0x101c by rfl]
    rfl
  exact .steps args (by decide) (.hash op .message (Nat.le_refl 1)
    (.steps exit (by decide) (.accept halt (by decide))))

private theorem run {m : Message} {pk : PublicKey} {buf : Bytes 2752}
    {s : MachineState} (start : Loaded .verify program (m,pk,buf) s) (h : Hash) :
    Run program h (Issued.Parsed wire h (ask m) (covered h m pk) buf)
      (some (ask m (wire.salt buf))) s 1 7 := by
  have inputs := start.inputs
  change (readBuffer s 48 32, readBuffer s 32 16, readBuffer s 80 2752) = (m,pk,buf) at inputs
  obtain ⟨msg, rest⟩ := Prod.mk.inj inputs
  have sig := (Prod.mk.inj rest).2
  have valid : Issued.Parsed wire h (ask m) (covered h m pk) buf →
      (s.getByte 112).zeroExtend 64 = 0 := by
    rintro ⟨body, parse, good⟩
    have eq : buf = body := Option.some.inj parse
    subst body
    have marker := readBuffer_getByte_eq s 80 2752 32 (by decide)
    rw [sig] at marker
    rw [show s.getByte 112 = buf.extractLsb' 256 8 from marker]
    exact good
  have qeq : (⟨0, readBuffer s 48 64⟩ : Query) = ask m (wire.salt buf) := by
    have w := block s
    rw [sig, msg] at w
    exact congrArg (fun v : Bytes 64 => (⟨0, v⟩ : Query)) w
  refine (guard s h _ start.pc valid).bind ?_
  rintro p t b o ⟨rfl, rfl, rfl, rfl⟩
  exact finish s h _ qeq (start.other _ (by decide)) (start.other _ (by decide))

/-- All messages, public keys, buffers and fixed hashes. The accepted
case spends one block and seven ordinary cycles. On the EBREAK branch
the two preceding instructions and the fault are all charged. -/
theorem paths (kg sg : Image) : Paths (submission kg sg program) wire ask covered 7 := by
  intro h m pk buf
  have start := loaded (kg := kg) (sg := sg) (vf := program) .verify (m,pk,buf)
    (by decide : program.byteSize < MAX_PROGRAM_BYTES)
  exact .weaken (run start h) (by rw [VerifyPlan.candidate_counts.2.2.1]; decide) le_rfl

#print axioms paths
end Alias29.U2752.Verifier.Example
