import OwnerBatchSkipCode2752

/-! For a root pair with matching labels, the caller uses the
completed STEP count to suppress duplicate first-pass offers. -/
namespace Alias29.U2752.OwnerBatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc out word Span branch)
open OwnerMatched (Site shift)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {b : Word} {i : Nat} {s t : MachineState}

def rounds (s : MachineState) := word s (s.getReg .x6) 24
def childStart (s : MachineState) (off : Nat) := word s (s.getReg .x28) off

def leftEnd (s : MachineState) :=
  (((rounds s + 1) >>> (1 : Nat)) <<< (5 : Nat)) + childStart s 0
def rightEnd (s : MachineState) :=
  ((rounds s >>> (1 : Nat)) <<< (5 : Nat)) + childStart s 64

def newLeft (s : MachineState) := !(s.getReg .x17).ult (leftEnd s)
def newRight (s : MachineState) := !(s.getReg .x18).ult (rightEnd s)
def skipped (s : MachineState) := !(newLeft s || newRight s)

def skipCost (s : MachineState) := if newLeft s then 8 else if newRight s then 14 else 15
def skipClob : List Reg := [.x8,.x9,.x13]

private theorem field_lt (s : MachineState) (p : Word) (n : Nat) : (word s p n).toNat < 2^32 := by
  rw [word,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)]
  exact BitVec.isLt _

theorem left_nat (s : MachineState) :
    (leftEnd s).toNat = (childStart s 0).toNat + 32 * (((rounds s).toNat + 1) / 2) := by
  have hx : (rounds s).toNat < 2^32 := field_lt _ _ _
  have ha : (childStart s 0).toNat < 2^32 := field_lt _ _ _
  rw [leftEnd,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
    BitVec.toNat_add,show (1 : Word).toNat = 1 from rfl,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

theorem right_nat (s : MachineState) :
    (rightEnd s).toNat = (childStart s 64).toNat + 32 * ((rounds s).toNat / 2) := by
  have hx : (rounds s).toNat < 2^32 := field_lt _ _ _
  have ha : (childStart s 64).toNat < 2^32 := field_lt _ _ _
  rw [rightEnd,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

/-- The left child supplies the first draw. For odd STEP the left
prefix is one record longer than the right one. -/
theorem skipped_iff {l r : Nat}
    (left : (s.getReg .x17).toNat = (childStart s 0).toNat + 32*l)
    (right : (s.getReg .x18).toNat = (childStart s 64).toNat + 32*r) :
    skipped s = true ↔ l < ((rounds s).toNat+1)/2 ∧ r < (rounds s).toNat/2 := by
  simp [skipped,newLeft,newRight,BitVec.ult,left_nat,right_nat,left,right]

/-- In the alternating order, the later draw creates this pair. -/
theorem skipped_order {l r : Nat}
    (left : (s.getReg .x17).toNat = (childStart s 0).toNat + 32*l)
    (right : (s.getReg .x18).toNat = (childStart s 64).toNat + 32*r) :
    skipped s = true ↔ max (2*l) (2*r+1) < (rounds s).toNat := by
  rw [skipped_iff left right]
  omega

abbrev checkLeft.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.reg .x28))
  let e1 : E := (.un (.ld .wu 0) e0)
  let e2 : E := (.bin .add (.reg .x6) (.c 24#64))
  let e3 : E := (.ld e2)
  let e4 : E := (.un (.ld .wu 0) e3)
  let e5 : E := (.bin .add e4 (.c 1#64))
  let e6 : E := (.bin .srl e5 (.c 1#64))
  let e7 : E := (.bin .sll e6 (.c 5#64))
  let e8 : E := (.bin .add e7 e1)
  ⟨⟨{ RegFile.init with r8 := e1, r9 := e8, r13 := e4 }, [], [.align8 (.reg .x28), .valid ⟨(some (.reg .x28)), 0#64⟩ 4, .align8 (.reg .x6), .valid ⟨(some (.reg .x6)), 24#64⟩ 4]⟩, (.ite .geu (.reg .x17) e8 (.c 0x10c8#64) (.c 0x101c#64)), .branch, 7, 7⟩
theorem checkLeft : (symRun {} ((skipCode.drop 1).take 7) 0x1000 7) = some checkLeft.res := by rfl
abbrev checkRight.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x28) (.c 64#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.un (.ld .wu 0) e1)
  let e3 : E := (.bin .srl (.reg .x13) (.c 1#64))
  let e4 : E := (.bin .sll e3 (.c 5#64))
  let e5 : E := (.bin .add e4 e2)
  ⟨⟨{ RegFile.init with r8 := e2, r9 := e5 }, [], [.align8 (.reg .x28), .valid ⟨(some (.reg .x28)), 64#64⟩ 4]⟩, (.ite .geu (.reg .x18) e5 (.c 0x10ac#64) (.c 0x1018#64)), .branch, 6, 6⟩
theorem checkRight : (symRun {} ((skipCode.drop 8).take 6) 0x1000 6) = some checkRight.res := by rfl

private theorem skip_back (h : Site b i) (pc : s.pc = loc b (i+107)) :
    Steps Signer.image s 1 1 (s.setPC (loc b (i+85))) := by
  refine step (skip_at h) 14 (inst := .JAL .x0 (-88)) pc rfl ?_ rfl
  change some (s.setPC (s.pc + signExtend21 (-88))) = _
  rw [pc,show loc b (i+107) = loc b (i+85) + 88 from (shift 22).symm,
    BitVec.add_assoc,show (88 : Word) + signExtend21 (-88) = 0#64 by decide,BitVec.add_zero]

/-- Exact return to right_out for an old pair, or entry into offer
when one child is beyond its completed prefix. -/
theorem root_pair (h : Site b i) (pc : s.pc = loc b (i+93))
    (root : s.getReg .x4 = s.getReg .x6)
    (frame : Span (s.getReg .x6) 64) (kids : Span (s.getReg .x28) 128) :
    ∃ t, Steps Signer.image s (skipCost s) (skipCost s) t ∧
      t.pc = (if skipped s then loc b (i+85) else loc b (i+144)) ∧
      RegsPreserved skipClob s t ∧ t.mem = s.mem := by
  have test := root_test h pc
  rw [if_pos root] at test
  let u := s.setPC (loc b (i+94))
  let a := out (loc b (i+93)) 1 checkLeft.res u
  have valid : checkLeft.res.obligs u := by
    simp only [Result.obligs,checkLeft.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' first | constructor | exact kids.1 | exact frame.1 |
      exact kids.load 0 (by decide) (by decide) | exact frame.load 24 (by decide) (by decide)
  have first : Steps Signer.image u 7 7 a :=
    symRun_reloc checkLeft rfl (CodeAt.sub (skip_at h) 1 7 (by decide)) u (shift 1).symm valid
  have atLeft : a.pc = loc (loc b (i+93)) (if newLeft s then 51 else 8) :=
    branch 0x10c8 0x101c (by
      simp only [checkLeft.res,E.eval,CmpOp.eval,UnOp.eval,LoadKind.fromWord,
        BinOp.eval,newLeft,leftEnd,rounds,childStart,word,
        show alignToDword 0#64 = 0#64 from rfl,BitVec.add_zero]
      rfl) (by decide) (by decide)
  have keep : RegsPreserved skipClob s a :=
    SymState.regsPreserved (st := checkLeft.res.st) rfl u _
  by_cases fresh : newLeft s = true
  · rw [if_pos fresh] at atLeft
    simp [skipCost,skipped,fresh]
    exact ⟨a,test.trans first,atLeft.trans (shift 51),keep,rfl⟩
  rw [if_neg fresh] at atLeft
  let z := out (loc b (i+93)) 8 checkRight.res a
  have ok : checkRight.res.obligs a := by
    simp only [Result.obligs,checkRight.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' first | constructor | exact kids.1 | exact kids.load 64 (by decide) (by decide)
  have second : Steps Signer.image a 6 6 z :=
    symRun_reloc checkRight rfl (CodeAt.sub (skip_at h) 8 6 (by decide)) a atLeft ok
  have atRight : z.pc = loc (loc b (i+93)) (if newRight s then 51 else 14) :=
    branch 0x10ac 0x1018 (by
      simp only [checkRight.res,E.eval,CmpOp.eval,UnOp.eval,LoadKind.fromWord,
        BinOp.eval,newRight,rightEnd,rounds,childStart,word]
      rfl) (by decide) (by decide)
  have still : RegsPreserved skipClob a z :=
    SymState.regsPreserved (st := checkRight.res.st) rfl a _
  have all := keep.trans still (c := skipClob) (fun _ h => h) (fun _ h => h)
  have run := (test.trans first).trans second
  by_cases other : newRight s = true
  · rw [if_pos other] at atRight
    simp [skipCost,skipped,fresh,other]
    exact ⟨z,run,atRight.trans (shift 51),all,rfl⟩
  rw [if_neg other] at atRight
  have jump := skip_back h (atRight.trans (shift 14))
  simp [skipCost,skipped,fresh,other]
  exact ⟨_,run.trans jump,rfl,fun r hr => MachineState.getReg_setPC.trans (all r hr),rfl⟩

#print axioms skipped_iff
#print axioms root_pair
end Alias29.U2752.OwnerBatch
