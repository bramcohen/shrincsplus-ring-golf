import KeygenImageChecks
import SignImage2752

/-! Shared HT3 instructions of _read in generators/ht3_image_2752.py.
Index zero is seek, relative to the first instruction after _frames. -/

namespace Alias29.U2752.TopSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

def code : List (BitVec 32) :=
  [0x00620c63, 0x00426403, 0x00826483, 0x26947863, 0x01026403, 0x0e040863,
   0x01826683, 0x0016f713, 0x00671793, 0x01026403, 0x00f404b3, 0x0407c793,
   0x00f40433, 0x01c26803, 0x02081463, 0x0a039063, 0x00048213, 0xfbdff06f,
   0x00020493, 0x01426203, 0x01826683, 0x0016f713, 0x0404c413, 0x00046803,
   0x0004ea03, 0x0016da93, 0x005a9a93, 0x015a0a33, 0x00046b03, 0x015b0b33,
   0x00571a93, 0x015b0b33, 0x00038c63, 0x02c4ea83, 0x055a7263, 0x02c46a83,
   0x015b6463, 0x000a8b13, 0x018a6a83, 0x03687863, 0x01886b83, 0x02080813,
   0xff7a9ae3, 0x01022e23, 0x00071863, 0x000a0893, 0xfe080913, 0x0d00006f,
   0xfe080893, 0x000a0913, 0x0c40006f, 0x00168693, 0x00d22c23, 0x00022e23,
   0xf29ff06f, 0x00046803, 0x02c46a03, 0x410a0a33, 0x02c4ea83, 0x015a0a33,
   0x0004ea83, 0x415a0a33, 0x005a5a13, 0x1946f063, 0xf61ff06f]

theorem keygen : CodeAt Keygen.Image2752.image 0x137c code :=
  CodeAt.sub Keygen.Image2752.tree_at 141 65 (by decide)

theorem signer : CodeAt Signer.image 0x5a3c code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

def part (i n : Nat) := (code.drop i).take n

abbrev rootTest.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .eq (.reg .x4) (.reg .x6) (.c 0x1018#64) (.c 0x1004#64)), .branch, 1, 1⟩
theorem rootTest : (symRun {} (part 0 1) 0x1000 1) = some rootTest.res := by rfl
abbrev roomTest.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.reg .x4))
  let e1 : E := (.un (.ld .wu 4) e0)
  let e2 : E := (.bin .add (.reg .x4) (.c 8#64))
  let e3 : E := (.ld e2)
  let e4 : E := (.un (.ld .wu 0) e3)
  ⟨⟨{ RegFile.init with r8 := e1, r9 := e4 }, [], [.valid ⟨(some (.reg .x4)), 8#64⟩ 4, .align8 (.reg .x4), .valid ⟨(some (.reg .x4)), 4#64⟩ 4]⟩, (.ite .geu e1 e4 (.c 0x1278#64) (.c 0x100c#64)), .branch, 3, 3⟩
theorem roomTest : (symRun {} (part 1 3) 0x1000 3) = some roomTest.res := by rfl
abbrev tipTest.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x4) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.un (.ld .wu 0) e1)
  ⟨⟨{ RegFile.init with r8 := e2 }, [], [.align8 (.reg .x4), .valid ⟨(some (.reg .x4)), 16#64⟩ 4]⟩, (.ite .eq e2 (.c 0#64) (.c 0x10f4#64) (.c 0x1008#64)), .branch, 2, 2⟩
theorem tipTest : (symRun {} (part 4 2) 0x1000 2) = some tipTest.res := by rfl
abbrev children.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x4) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.un (.ld .wu 0) e1)
  let e3 : E := (.bin .add (.reg .x4) (.c 24#64))
  let e4 : E := (.ld e3)
  let e5 : E := (.un (.ld .wu 0) e4)
  let e6 : E := (.bin .and e5 (.c 1#64))
  let e7 : E := (.bin .sll e6 (.c 6#64))
  let e8 : E := (.bin .xor e7 (.c 64#64))
  let e9 : E := (.un (.ld .wu 4) e4)
  ⟨⟨{ RegFile.init with r8 := (.bin .add e2 e8), r9 := (.bin .add e2 e7), r13 := e5, r14 := e6, r15 := e8, r16 := e9 }, [], [.valid ⟨(some (.reg .x4)), 28#64⟩ 4, .valid ⟨(some (.reg .x4)), 16#64⟩ 4, .align8 (.reg .x4), .valid ⟨(some (.reg .x4)), 24#64⟩ 4]⟩, (.ite .ne e9 (.c 0#64) (.c 0x1048#64) (.c 0x1024#64)), .branch, 9, 9⟩
theorem children : (symRun {} (part 6 9) 0x1000 9) = some children.res := by rfl
abbrev batchTest.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ne (.reg .x7) (.c 0#64) (.c 0x10a0#64) (.c 0x1004#64)), .branch, 1, 1⟩
theorem batchTest : (symRun {} (part 15 1) 0x1000 1) = some batchTest.res := by rfl
abbrev descend.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r4 := (.reg .x9) }, [], []⟩, (.c 0xfc0#64), .jump, 2, 2⟩
theorem descend : (symRun {} (part 16 2) 0x1000 2) = some descend.res := by rfl
abbrev parent.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x4) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.un (.ld .wu 4) e1)
  let e3 : E := (.bin .xor (.reg .x4) (.c 64#64))
  let e4 : E := (.bin .add e2 (.c 24#64))
  let e5 : E := (.ld e4)
  let e6 : E := (.un (.ld .wu 0) e5)
  ⟨⟨{ RegFile.init with r4 := e2, r8 := e3, r9 := (.reg .x4), r13 := e6, r14 := (.bin .and e6 (.c 1#64)), r16 := (.un (.ld .wu 0) (.ld e3)) }, [], [.align8 e3, .valid ⟨(some e3), 0#64⟩ 4, .align8 e2, .valid ⟨(some e2), 24#64⟩ 4, .align8 (.reg .x4), .valid ⟨(some (.reg .x4)), 20#64⟩ 4]⟩, (.c 0x1018#64), .fuel, 6, 6⟩
theorem parent : (symRun {} (part 18 6) 0x1000 6) = some parent.res := by rfl
abbrev starts.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .srl (.reg .x13) (.c 1#64))
  let e1 : E := (.bin .sll e0 (.c 5#64))
  let e2 : E := (.bin .sll (.reg .x14) (.c 5#64))
  ⟨⟨{ RegFile.init with r20 := (.bin .add (.un (.ld .wu 0) (.ld (.reg .x9))) e1), r21 := e2, r22 := (.bin .add (.bin .add (.un (.ld .wu 0) (.ld (.reg .x8))) e1) e2) }, [], [.align8 (.reg .x8), .valid ⟨(some (.reg .x8)), 0#64⟩ 4, .align8 (.reg .x9), .valid ⟨(some (.reg .x9)), 0#64⟩ 4]⟩, (.ite .eq (.reg .x7) (.c 0#64) (.c 0x1038#64) (.c 0x1024#64)), .branch, 9, 9⟩
theorem starts : (symRun {} (part 24 9) 0x1000 9) = some starts.res := by rfl
abbrev checkDraw.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x9) (.c 40#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.un (.ld .wu 4) e1)
  ⟨⟨{ RegFile.init with r21 := e2 }, [], [.align8 (.reg .x9), .valid ⟨(some (.reg .x9)), 44#64⟩ 4]⟩, (.ite .geu (.reg .x20) e2 (.c 0x1048#64) (.c 0x1008#64)), .branch, 2, 2⟩
theorem checkDraw : (symRun {} (part 33 2) 0x1000 2) = some checkDraw.res := by rfl
abbrev checkEnd.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x8) (.c 40#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.un (.ld .wu 4) e1)
  ⟨⟨{ RegFile.init with r21 := e2 }, [], [.align8 (.reg .x8), .valid ⟨(some (.reg .x8)), 44#64⟩ 4]⟩, (.ite .ltu (.reg .x22) e2 (.c 0x100c#64) (.c 0x1008#64)), .branch, 2, 2⟩
theorem checkEnd : (symRun {} (part 35 2) 0x1000 2) = some checkEnd.res := by rfl
abbrev clip.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r22 := (.reg .x21) }, [], []⟩, (.c 0x1004#64), .fuel, 1, 1⟩
theorem clip : (symRun {} (part 37 1) 0x1000 1) = some clip.res := by rfl
abbrev drawLabel.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r21 := (.un (.ld .wu 0) (.ld (.bin .add (.reg .x20) (.c 24#64)))) }, [], [.align8 (.reg .x20), .valid ⟨(some (.reg .x20)), 24#64⟩ 4]⟩, (.c 0x1004#64), .fuel, 1, 1⟩
theorem drawLabel : (symRun {} (part 38 1) 0x1000 1) = some drawLabel.res := by rfl
abbrev exhausted.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .geu (.reg .x16) (.reg .x22) (.c 0x1030#64) (.c 0x1004#64)), .branch, 1, 1⟩
theorem exhausted : (symRun {} (part 39 1) 0x1000 1) = some exhausted.res := by rfl
abbrev compareLabel.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x16) (.c 24#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.un (.ld .wu 0) e1)
  ⟨⟨{ RegFile.init with r16 := (.bin .add (.reg .x16) (.c 32#64)), r23 := e2 }, [], [.align8 (.reg .x16), .valid ⟨(some (.reg .x16)), 24#64⟩ 4]⟩, (.ite .ne (.reg .x21) e2 (.c 0xffc#64) (.c 0x100c#64)), .branch, 3, 3⟩
theorem compareLabel : (symRun {} (part 40 3) 0x1000 3) = some compareLabel.res := by rfl
abbrev putCursor.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [(⟨(some (.reg .x4)), 24#64⟩, (.bin (.st .w 4) (.ld (.bin .add (.reg .x4) (.c 24#64))) (.reg .x16)))], [.align8 (.reg .x4), .valid ⟨(some (.reg .x4)), 28#64⟩ 4]⟩, (.ite .ne (.reg .x14) (.c 0#64) (.c 0x1014#64) (.c 0x1008#64)), .branch, 2, 2⟩
theorem putCursor : (symRun {} (part 43 2) 0x1000 2) = some putCursor.res := by rfl
abbrev leftDraw.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r17 := (.reg .x20), r18 := (.bin .add (.reg .x16) (.c 0xffffffffffffffe0#64)) }, [], []⟩, (.c 0x10d8#64), .jump, 3, 3⟩
theorem leftDraw : (symRun {} (part 45 3) 0x1000 3) = some leftDraw.res := by rfl
abbrev rightDraw.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r17 := (.bin .add (.reg .x16) (.c 0xffffffffffffffe0#64)), r18 := (.reg .x20) }, [], []⟩, (.c 0x10cc#64), .jump, 3, 3⟩
theorem rightDraw : (symRun {} (part 48 3) 0x1000 3) = some rightDraw.res := by rfl
abbrev increment.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x13) (.c 1#64))
  ⟨⟨{ RegFile.init with r13 := e0 }, [(⟨(some (.reg .x4)), 24#64⟩, (.bin (.st .w 4) (.bin (.st .w 0) (.ld (.bin .add (.reg .x4) (.c 24#64))) e0) (.c 0#64)))], [.valid ⟨(some (.reg .x4)), 28#64⟩ 4, .align8 (.reg .x4), .valid ⟨(some (.reg .x4)), 24#64⟩ 4]⟩, (.c 0xf34#64), .jump, 4, 4⟩
theorem increment : (symRun {} (part 51 4) 0x1000 4) = some increment.res := by rfl
abbrev totals.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.reg .x8))
  let e1 : E := (.un (.ld .wu 0) e0)
  let e2 : E := (.bin .add (.reg .x8) (.c 40#64))
  let e3 : E := (.ld e2)
  let e4 : E := (.un (.ld .wu 4) e3)
  let e5 : E := (.bin .sub e4 e1)
  let e6 : E := (.bin .add (.reg .x9) (.c 40#64))
  let e7 : E := (.ld e6)
  let e8 : E := (.un (.ld .wu 4) e7)
  let e9 : E := (.bin .add e5 e8)
  let e10 : E := (.ld (.reg .x9))
  let e11 : E := (.un (.ld .wu 0) e10)
  let e12 : E := (.bin .sub e9 e11)
  let e13 : E := (.bin .srl e12 (.c 5#64))
  ⟨⟨{ RegFile.init with r16 := e1, r20 := e13, r21 := e11 }, [], [.valid ⟨(some (.reg .x9)), 0#64⟩ 4, .align8 (.reg .x9), .valid ⟨(some (.reg .x9)), 44#64⟩ 4, .valid ⟨(some (.reg .x8)), 44#64⟩ 4, .align8 (.reg .x8), .valid ⟨(some (.reg .x8)), 0#64⟩ 4]⟩, (.ite .geu (.reg .x13) e13 (.c 0x11a0#64) (.c 0x1024#64)), .branch, 9, 9⟩
theorem totals : (symRun {} (part 55 9) 0x1000 9) = some totals.res := by rfl
abbrev back.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.c 0xf60#64), .jump, 1, 1⟩
theorem back : (symRun {} (part 64 1) 0x1000 1) = some back.res := by rfl

def loc (base : Word) (i : Nat) := base + BitVec.ofNat 64 (4*i)
def out (base : Word) (i : Nat) (r : Result) (s : MachineState) :=
  r.st.toState s (r.pc.eval s + (loc base i - 0x1000#64))

variable {im : Image} {base : Word} {i n j : Nat} {s t : MachineState} {r : Result}

theorem segment (c : CodeAt im base code)
    (run : symRun {} (part i n) 0x1000 n = some r)
    (indep : allPcIndep (part i n) = true) (bound : i+n ≤ 65)
    (pc : s.pc = loc base i) (valid : r.obligs s) :
    Steps im s r.steps r.cycles (out base i r s) :=
  symRun_reloc run indep (CodeAt.sub c i n bound) s pc valid

/-- The owner's shorter tip moves the full and matched targets nine
instructions earlier. These are the four instructions that refer to them. -/
def ownerCode : List (BitVec 32) :=
  ((((code.set 3 0x24947663).set 47 0x0ac0006f).set 50 0x0a00006f).set 63 0x1546fe63)

/-- HT1 and HT2 use the longer, two-query tip. The four owner jump
words do not occur in HT3, so retargeting them leaves HT3 fixed. -/
private def retarget (x : BitVec 32) : BitVec 32 :=
  if x == 0x24947663 then 0x2a947863 else
  if x == 0x0ac0006f then 0x1100006f else
  if x == 0x0a00006f then 0x1040006f else
  if x == 0x1546fe63 then 0x1d46f063 else x

def middleCode : List (BitVec 32) := ownerCode.map retarget

private theorem middle_slice (same : (ownerCode.drop i).take n = part i n) :
    (middleCode.drop i).take n = part i n := by
  rw [middleCode,← List.map_drop,← List.map_take,same,part,List.map_take,List.map_drop,
    show code.map retarget = code from rfl]

/-- A common block can use any checked layout. Its entire instruction
slice must agree, even for a path that exits early. -/
def Shared (im : Image) (base : Word) : Prop :=
  CodeAt im base code ∨ CodeAt im base ownerCode ∨ CodeAt im base middleCode

theorem Shared.segment (c : Shared im base)
    (run : symRun {} (part i n) 0x1000 n = some r)
    (indep : allPcIndep (part i n) = true) (bound : i+n ≤ 65)
    (same : (ownerCode.drop i).take n = part i n)
    (pc : s.pc = loc base i) (valid : r.obligs s) :
    Steps im s r.steps r.cycles (out base i r s) := by
  rcases c with h | h | h
  · exact TopSeek.segment h run indep bound pc valid
  · have atOwner : CodeAt im (loc base i) (part i n) := by
      rw [← same]
      exact CodeAt.sub h i n bound
    exact symRun_reloc run indep atOwner s pc valid
  · have atMiddle : CodeAt im (loc base i) (part i n) := by
      rw [← middle_slice same]
      exact CodeAt.sub h i n bound
    exact symRun_reloc run indep atMiddle s pc valid

theorem dest {x : Word} (pc : r.pc.eval s = x)
    (eq : BitVec.ofNat 64 (4*i) + (x - 0x1000#64) = BitVec.ofNat 64 (4*j)) :
    (out base i r s).pc = loc base j := by
  change r.pc.eval s + (loc base i - 0x1000#64) = _
  rw [pc]
  exact bv_reloc_off base _ _ _ eq

/-- The only store in _read is to the word containing STEP and CUR. -/
def scratch : List Reg := [.x4,.x8,.x9,.x13,.x14,.x15,.x16,.x17,.x18,.x20,.x21,.x22,.x23]

structure Kept (s t : MachineState) : Prop where
  regs : RegsPreserved scratch s t
  mem : t.mem = s.mem

theorem kept (ok : regFilePreserved scratch r.st.regs = true) (empty : r.st.mem = []) :
    Kept s (out base i r s) := by
  refine ⟨SymState.regsPreserved (st := r.st) ok s _, ?_⟩
  change memEval s r.st.mem = _
  rw [empty]
  rfl

theorem Kept.trans {u : MachineState} (a : Kept s t) (b : Kept t u) : Kept s u :=
  ⟨a.regs.trans b.regs (fun _ h => h) (fun _ h => h), b.mem.trans a.mem⟩

/-- A 64-byte frame or a 32-byte slot, aligned on a doubleword. -/
def Span (p : Word) (n : Nat) := p.toNat % 8 = 0 ∧ p.toNat + n ≤ MEMORY_BYTES

theorem Span.load {p : Word} {size : Nat} (h : Span p size) (off : Word)
    (al : off.toNat % 4 = 0) (fit : off.toNat + 4 ≤ size) :
    accessValid (p + off) 4 = true := by
  obtain ⟨aligned, bound⟩ := h
  unfold MEMORY_BYTES at bound
  have val : (p+off).toNat = p.toNat + off.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  apply accessValid_of_nat <;> simp only [MEMORY_BYTES, val] <;> omega

def word (s : MachineState) (p : Word) (off : Nat) : Word :=
  (extractWord32 (s.getMem (p + alignToDword (BitVec.ofNat 64 off)))
    (byteOffset (BitVec.ofNat 64 off) / 4)).zeroExtend 64

theorem word_eq_getWord32 {p : Word} (align : p.toNat % 8 = 0) (s : MachineState) (off : Nat) :
    word s p off = (s.getWord32 (p + BitVec.ofNat 64 off)).zeroExtend 64 := by
  change _ = LoadKind.wu.read s (p + BitVec.ofNat 64 off)
  have a := aligned_add p (BitVec.ofNat 64 off) align
  rw [LoadKind.read_sub _ _ _ (by decide), a.1, a.2]
  rfl

#print axioms keygen
#print axioms signer
#print axioms segment
#print axioms dest
#print axioms kept
#print axioms Kept.trans
#print axioms Span.load
#print axioms word_eq_getWord32
end Alias29.U2752.TopSeek
