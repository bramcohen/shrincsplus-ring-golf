import SigningTraversalPaths
import Alias29Query
import InitialStateStackPointer
import InitialStateZero

/-! Test the two projections on a small RV64 program. Each scan
queries the same 64 zero bytes. The first answer stays at address 64
and later answers go to 96. On issue the first word must agree with
the last digest. Costs must also cover unequal answers. -/

namespace Alias29.U2752.Signer.Example
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 SignLoop Issued OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery packWords_toNat)
set_option autoImplicit false
set_option maxRecDepth 7200
set_option maxHeartbeats 900000

inductive End where | issue | exhausted | fault

def slots : End → Nat
  | .exhausted => 1
  | _ => 2

def image (last : End) : Image :=
  ⟨List.append (α := BitVec 32) [0x00300993, 0x04000593, 0x04000613, -- limit 3, length 64, destination 64
    0x73, 0x06000613, 0x00190913,       -- skip, move destination, increment x18
    0x73, 0x00190913, 0x001a0a13]    -- retry, increment x18 and x20
    (match last with
     | .issue => [0x73, 0x00100293, 0x73]              -- HASH then HALT 0
     | .exhausted => [0x00100293, 0x00100513, 0x73]    -- HALT 1
     | .fault => [0x00100073]), []⟩                    -- EBREAK

def demo (last : End) : Submission :=
  ⟨⟨8⟩, ⟨160,128,192,64⟩, fun
    | .sign => image last
    | _ => ⟨[0x00100293, 0x73], []⟩⟩
def plan : Plan := ⟨⟨0,1,0,0⟩, ⟨3,2,2,3⟩⟩
def registers : Registers := ⟨.x18, .x19, .x20⟩
def wire : Wire 8 Unit Word :=
  ⟨fun _ w => w, fun _ => (), id, some, fun _ _ => rfl, fun _ => rfl⟩
def q := mkQuery 1 (by decide) (fun _ => 0)
def check (_ : Hash) (_ : Message) (_ : PublicKey) (w : Word) (a : BitVec 256) :=
  w = a.extractLsb' 0 64

private def boot (sk : SecretKey) (m : Message) :=
  let u := initialState (demo .issue) .sign (sk,m)
  { u with pc := 4096, regs := fun r : Reg => if r = Reg.x0 ∨ r = Reg.x2 then u.regs r else 0 }

private theorem start (last : End) (sk : SecretKey) (m : Message) :
    initialState (demo last) .sign (sk,m) = boot sk m := by
  change initialState (demo .issue) .sign (sk,m) = _
  refine MachineState.ext' ?_ rfl rfl (initialState_pc _ _ _) rfl rfl rfl rfl
  funext r
  unfold boot
  dsimp only
  split
  · rfl
  · rename_i other
    have h := initialState_getReg_other (demo .issue) .sign (sk,m) r (fun e => other (.inr e))
    cases r <;> first | exact h | exact (other (.inl rfl)).elim

private def header (u : MachineState) :=
  ([0,8,16,24,32,40,48,56] : List Word).map u.getMem

private theorem zero (sk : SecretKey) (m : Message) (i : Nat) (hi : i < 8) :
    (boot sk m).getMem (BitVec.ofNat 64 (8*i)) = 0 := by
  apply initialState_getMem_outside (demo .issue) .sign (sk,m)
  · intro b hb
    simp only [inputBuffers, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> left <;> simp [demo, BitVec.toNat_ofNat] <;> omega
  · intro b hb
    simp only [inputBuffers, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> simp [demo, bytes]
  · have : (BitVec.ofNat 64 (8*i)).toNat < 64 := by rw [BitVec.toNat_ofNat]; omega
    exact lt_trans this (by decide)
  · decide

private def first (sk : SecretKey) (m : Message) :=
  let u := boot sk m
  let v := execInstrBr u (.ADDI .x19 .x0 3)
  execInstrBr (execInstrBr v (.ADDI .x11 .x0 64)) (.ADDI .x12 .x0 64)

private def second (sk : SecretKey) (m : Message) (a : BitVec 256) :=
  let v := writeHash (first sk m) a
  execInstrBr (execInstrBr v (.ADDI .x12 .x0 96)) (.ADDI .x18 .x18 1)

private def third (sk : SecretKey) (m : Message) (a b : BitVec 256) :=
  let v := writeHash (second sk m a) b
  execInstrBr (execInstrBr v (.ADDI .x18 .x18 1)) (.ADDI .x20 .x20 1)

private inductive LoopAt (sk : SecretKey) (m : Message) : Ready where
  | start {c} : LoopAt sk m c (first sk m)
  | skip {c : Cases} (a) (seen : ∀ h pk, c h pk → h q = a) : LoopAt sk m c (second sk m a)
  | retry {c : Cases} (a b) (seen : ∀ h pk, c h pk → h q = a) : LoopAt sk m c (third sk m a b)

private theorem atPC (pc : Word) {u : MachineState} {im : Image} {i : Instruction}
    (here : u.pc = pc) (op : fetch im (initialMachine.setPC pc) = some i) :
    fetch im u = some i := by
  rw [fetch, here]
  exact op

private theorem add {im : Image} {u : MachineState} (rd rs : Reg) (n : BitVec 12)
    (op : fetch im u = some (.base (.ADDI rd rs n))) :
    Steps im u 1 1 (execInstrBr u (.ADDI rd rs n)) :=
  .step op rfl (.refl _)

private theorem call (sk : SecretKey) (m : Message) {im : Image} {u : MachineState} (dst : Word)
    (op : fetch im u = some (.base .ECALL)) (mode : u.getReg .x5 = 0)
    (src : u.getReg .x10 = 0) (len : u.getReg .x11 = 64) (out : u.getReg .x12 = dst)
    (al : dst.toNat % 8 = 0) (room : dst.toNat + 32 ≤ MEMORY_BYTES)
    (empty : header u = header (boot sk m)) : QueryAt im q u := by
  refine ⟨op, mode, hashArgumentsValid_of u 0 dst 1 src len out (by decide) (by decide)
    (by decide) al room, ?_⟩
  apply hashInput_eq_mkQuery u 0 1 (by decide) (fun _ => 0) src len (by decide) (by decide)
  intro i hi
  have same := congrArg (fun xs => xs.getD i 0) empty
  have z := zero sk m i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact same.trans z

private theorem readback (u : MachineState) :
    readOutput (demo .issue).sizes (demo .issue).layout .sign u = u.getMem 64 := by
  change readBuffer u (64#64).toNat (8*1) = _
  rw [readBuffer_eq_packWords _ _ _ (by decide) (by decide)]
  apply BitVec.eq_of_toNat_eq
  simp [packWords_toNat]

private theorem issued (sk : SecretKey) (m : Message) (a b : BitVec 256) (c : Cases)
    (seen : ∀ h pk, c h pk → h q = a) :
    Scan (demo .issue) plan registers (LoopAt sk m) wire (fun _ => q)
      (fun h => check h m) c (third sk m a b) := by
  refine .next ⟨(), call sk m 96 (atPC 4132 rfl rfl) rfl rfl rfl rfl (by decide) (by decide) rfl, le_rfl, ?_⟩
  · intro d
    let v := writeHash (third sk m a b) d
    let y := execInstrBr v (.ADDI .x5 .x0 1)
    have run : Steps (image .issue) v 1 1 y := add .x5 .x0 1 (atPC 4136 rfl rfl)
    have endOp : Halt (image .issue) y := ⟨atPC 4140 rfl rfl,rfl,rfl⟩
    by_cases same : d = a
    · refine .steps run (.halt endOp ?_)
      intro _ _ _
      refine ⟨a.extractLsb' 0 64, by rw [same]; rfl, ?_⟩
      exact (readback y).trans rfl
    · refine .outside (fun h pk ok => same (ok.2.symm.trans (seen h pk ok.1))) ?_
      exact .steps run (.stop endOp.op (by rw [endOp.mode]; simp))

theorem paths (last : End) : Paths (demo last) plan registers 3 (slots last) wire
    (fun _ _ => q) check := by
  intro sk m
  refine ⟨LoopAt sk m, ?_, ?_, ?_⟩
  · rw [start]
    refine .steps (o := 2) (add .x19 .x0 3 (atPC 4096 rfl rfl)) ?_
    refine .steps (o := 1) (add .x11 .x0 64 (atPC 4100 rfl rfl)) ?_
    refine .steps (o := 0) (add .x12 .x0 64 (atPC 4104 rfl rfl)) (.next ?_)
    exact ⟨.start, rfl, rfl, rfl⟩
  · intro c u hu done
    cases hu with
    | start =>
      change 3 ≤ 0 ∨ slots last ≤ 0 at done
      cases last <;> simp [slots] at done
    | skip a _ =>
      change 3 ≤ 1 ∨ slots last ≤ 0 at done
      cases last <;> simp [slots] at done
    | retry a b _ =>
      change 3 ≤ 2 ∨ slots last ≤ 1 at done
      cases last <;> simp [slots] at done
      exact .steps (add .x5 .x0 1 (atPC 4132 rfl rfl)) (.steps (add .x10 .x0 1 (atPC 4136 rfl rfl))
        (.stop (atPC 4140 rfl rfl) rfl (fun _ => (by decide : (1#64) ≠ 0))))
  · intro c u hu _ room
    cases hu with
    | start =>
      refine .next ⟨(), call sk m 64 (atPC 4108 rfl rfl) rfl rfl rfl rfl (by decide) (by decide) rfl, le_rfl, ?_⟩
      · intro a
        refine .steps (o := 1) (add .x12 .x0 96 (atPC 4112 rfl rfl)) ?_
        refine .steps (o := 0) (add .x18 .x18 1 (atPC 4116 rfl rfl)) (.next ?_)
        exact Or.inl ⟨.skip a (fun _ _ ok => ok.2), rfl, rfl, rfl⟩
    | skip a seen =>
      refine .next ⟨(), call sk m 96 (atPC 4120 rfl rfl) rfl rfl rfl rfl (by decide) (by decide) rfl, le_rfl, ?_⟩
      · intro b
        refine .next (Or.inr ?_)
        refine .steps (o := 1) (add .x18 .x18 1 (atPC 4124 rfl rfl)) ?_
        refine .steps (o := 0) (add .x20 .x20 1 (atPC 4128 rfl rfl)) (.next ?_)
        exact ⟨.retry a b (fun h pk ok => seen h pk ok.1), rfl, rfl, rfl⟩
    | retry a b seen =>
      change 1 < slots last at room
      cases last with
      | issue => exact issued sk m a b c seen
      | exhausted => exact (Nat.lt_irrefl 1 room).elim
      | fault =>
        exact (Traversal.fault (i := .base .EBREAK) (atPC 4132 rfl rfl) (by intro e; cases e) rfl).weaken
          (Nat.zero_le _) (by decide)

theorem run (last : End) (h : Hash) (sk : SecretKey) (m : Message) :
    let result := evalWithAnswerFn h ((demo last).run .sign (sk,m))
    result.compressions ≤ 3 ∧ result.cycles ≤ 406 ∧
    ∀ pk buf, (evalWithAnswerFn h ((demo last).run .keygen sk)).output = some pk →
      result.output = some buf → buf = (h q).extractLsb' 0 64 := by
  have fits : slots last < 2^64 := by cases last <;> decide
  obtain ⟨paid, correct⟩ := (paths last).fields fits
  obtain ⟨blocks, cycles⟩ := paid.run fits h (sk,m)
  refine ⟨blocks.trans ?_, cycles.trans ?_, ?_⟩
  · cases last <;> decide
  · cases last <;> decide
  · intro pk buf key out
    obtain ⟨b, parsed, ok⟩ := (correct h sk m pk key).parsed out
    exact (Option.some.inj parsed).trans ok

#print axioms paths
#print axioms run
end Alias29.U2752.Signer.Example
