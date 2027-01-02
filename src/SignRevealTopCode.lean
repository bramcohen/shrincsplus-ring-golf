import SignReveal

/-! Retained marks in the 2,752-byte signer's HT3 reveal. The first
chain has one fewer mark. Two LDs and one LWU read separate banks. -/

namespace Alias29.U2752.Signer.Scan.Reveal.Top
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 14500
set_option maxHeartbeats 1500000

def setupCode : List (BitVec 32) :=
  [0x000421b7, 0x00071237, 0xa8020213, 0x008302b7, 0x01600313, 0x83013383,
   0x3b100413, 0x028383b3, 0x00439413, 0x008282b3, 0x00e405b7, 0x00239393, 0x007585b3]
def indexCode : List (BitVec 32) :=
  [0x02a00413, 0xfea30493, 0x0014b493, 0x40940433, 0x00140613, 0x0001b483,
   0x40940433, 0x00241493, 0x00b484b3]
def copyCode : List (BitVec 32) :=
  [0x00923823, 0x00441413, 0x00540433, 0x00043483, 0x00923023, 0x00843483,
   0x00923423, 0x00818193, 0x01820213, 0x00461413, 0x008282b3, 0x00261413,
   0x008585b3, 0xfff30313, 0xfa0310e3]
abbrev setup.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x2) (.c 0xfffffffffffff830#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .mul e1 (.c 0x3b1#64))
  let e3 : E := (.bin .sll e2 (.c 4#64))
  let e4 : E := (.bin .sll e2 (.c 2#64))
  ⟨⟨{ RegFile.init with r3 := (.c 0x42000#64), r4 := (.c 0x70a80#64), r5 := (.bin .add e3 (.c 0x830000#64)), r6 := (.c 22#64), r7 := e4, r8 := e3, r11 := (.bin .add e4 (.c 0xe40000#64)) }, [], [.valid ⟨(some (.reg .x2)), 0xfffffffffffff830#64⟩ 8]⟩, (.c 0x1d9c#64), .fuel, 13, 16⟩
theorem setup : (symRun {} setupCode 0x1d68#64 13) = some setup.res := by rfl
abbrev index.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x6) (.c 0xffffffffffffffea#64))
  let e1 : E := (.bin .sltu e0 (.c 1#64))
  let e2 : E := (.bin .sub (.c 42#64) e1)
  let e3 : E := (.ld (.reg .x3))
  let e4 : E := (.bin .sub e2 e3)
  ⟨⟨{ RegFile.init with r8 := e4, r9 := (.bin .add (.bin .sll e4 (.c 2#64)) (.reg .x11)), r12 := (.bin .add e2 (.c 1#64)) }, [], [.valid ⟨(some (.reg .x3)), 0#64⟩ 8]⟩, (.c 0x1dc0#64), .fuel, 9, 9⟩
theorem index : (symRun {} indexCode 0x1d9c#64 9) = some index.res := by rfl
abbrev copy.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x6) (.c 0xffffffffffffffff#64))
  let e1 : E := (.bin .sll (.reg .x12) (.c 2#64))
  let e2 : E := (.bin .sll (.reg .x8) (.c 4#64))
  let e3 : E := (.bin .add e2 (.reg .x5))
  let e4 : E := (.bin .add e3 (.c 8#64))
  let e5 : E := (.ld e4)
  ⟨⟨{ RegFile.init with r3 := (.bin .add (.reg .x3) (.c 8#64)), r4 := (.bin .add (.reg .x4) (.c 24#64)), r5 := (.bin .add (.reg .x5) (.bin .sll (.reg .x12) (.c 4#64))), r6 := e0, r8 := e1, r9 := e5, r11 := (.bin .add (.reg .x11) e1) }, [(⟨(some (.reg .x4)), 8#64⟩, e5), (⟨(some (.reg .x4)), 0#64⟩, (.ld e3)), (⟨(some (.reg .x4)), 16#64⟩, (.reg .x9))], [.valid ⟨(some (.reg .x4)), 8#64⟩ 8, .ne ⟨(some e3), 8#64⟩ ⟨(some (.reg .x4)), 16#64⟩, .ne ⟨(some e3), 8#64⟩ ⟨(some (.reg .x4)), 0#64⟩, .valid ⟨(some e3), 8#64⟩ 8, .valid ⟨(some (.reg .x4)), 0#64⟩ 8, .ne ⟨(some e3), 0#64⟩ ⟨(some (.reg .x4)), 16#64⟩, .valid ⟨(some e3), 0#64⟩ 8, .valid ⟨(some (.reg .x4)), 16#64⟩ 8]⟩, (.ite .ne e0 (.c 0#64) (.c 0x1d9c#64) (.c 0x1e00#64)), .branch, 15, 15⟩
theorem copy : (symRun { noAlias := true } copyCode 0x1dc4#64 15) = some copy.res := by rfl

theorem code_at : CodeAt image 0x1d68 (setupCode ++ indexCode ++ [0x0004e483] ++ copyCode) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

variable {entry s t : MachineState} {i leaf : Nat}

def width (i : Nat) := if i = 0 then 42 else 43
def offset (leaf i : Nat) := 945*leaf + (43*i - 1)
def mark (leaf i : Nat) (s : MachineState) :=
  offset leaf i + (width i - 1 - (digit s i).toNat)
def low (k : Nat) := atN (0x830000+16*k)
def high (k : Nat) := atN (0xe40000+4*k)

def value (leaf i : Nat) (s : MachineState) : Record :=
  let k := mark leaf i s
  ⟨s.getMem (low k), s.getMem (low k+8), (s.getWord32 (high k)).zeroExtend 64⟩

structure Cursor (leaf i : Nat) (s : MachineState) : Prop where
  pc : s.pc = if i < 22 then 0x1d9c else 0x1e00
  base : s.getReg .x2 = 0x18d0
  dig : s.getReg .x3 = atN (0x42000 + 8*i)
  out : s.getReg .x4 = atN (0x70a80 + 24*i)
  lo : s.getReg .x5 = low (offset leaf i)
  left : s.getReg .x6 = atN (22 - i)
  hi : s.getReg .x11 = high (offset leaf i)

def read32 (s : MachineState) :=
  (s.setReg .x9 ((s.getWord32 (s.getReg .x9)).zeroExtend 64)).setPC (s.pc+4)

theorem load (pc : s.pc = 0x1dc0) (ok : accessValid (s.getReg .x9) 4 = true) :
    Steps image s 1 1 (read32 s) := by
  have code : CodeAt image 0x1dc0 [0x0004e483] := CodeAt.sub code_at 22 1 (by decide)
  have op : fetch image s = some (.base (.LWU .x9 .x9 0)) := (code.fetch s pc).trans rfl
  refine Steps.step op ?_ (.refl _)
  rw [classify_sound (m := .load .wu .x9 .x9 0) rfl, Micro.exec,
    show s.getReg .x9 + 0 = s.getReg .x9 from BitVec.add_zero _, LoadKind.width, if_pos ok]
  rfl

theorem shifted (n x : Nat) : atN x <<< n = atN (x*2^n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, atN, atN, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_mul_mod]

theorem low_add (x k : Nat) : (atN x <<< (4 : Nat)) + low k = low (k+x) := by
  rw [shifted, low, plus, low]
  congr 1
  omega

theorem high_add (x k : Nat) : (atN x <<< (2 : Nat)) + high k = high (k+x) := by
  rw [shifted, high, plus, high]
  congr 1
  omega

theorem setupRun (pc : entry.pc = 0x1d68) (base : entry.getReg .x2 = 0x18d0)
    (sel : (entry.getMem 0x1100).toNat = leaf) :
    ∃ t, Steps image entry 13 16 t ∧ Cursor leaf 0 t ∧ ∀ p, t.getMem p = entry.getMem p := by
  have code : CodeAt image 0x1d68 setupCode := CodeAt.sub code_at 0 13 (by decide)
  have slot : entry.getMem (entry.getReg .x2 + 18446744073709549616) * 945 = atN (945*leaf) := by
    rw [base, show (0x18d0 : Word) + 18446744073709549616 = 0x1100 from rfl,
      ← sel, Nat.mul_comm, atN, BitVec.ofNat_mul, BitVec.ofNat_toNat]
    rfl
  refine ⟨_, symRun_sound setup code entry pc ?_, ⟨rfl, base, rfl, rfl, ?_, rfl, ?_⟩, fun _ => rfl⟩
  · change accessValid (entry.getReg .x2 + 18446744073709549616) 8 = true
    rw [base]
    decide
  · change ((entry.getMem (entry.getReg .x2 + 18446744073709549616) * 945) <<< (4 : Nat)) +
      low 0 = _
    rw [slot, low_add, Nat.zero_add]
    rfl
  · change ((entry.getMem (entry.getReg .x2 + 18446744073709549616) * 945) <<< (2 : Nat)) +
      high 0 = _
    rw [slot, high_add, Nat.zero_add]
    rfl

theorem clipped (hi : i < 22) :
    42 - (if (atN (22-i) + 18446744073709551594).ult 1 then 1 else 0) = atN (width i - 1) := by
  by_cases first : i = 0
  · subst i
    rfl
  have e : ¬ (atN (22-i) + 18446744073709551594).ult 1 := by
    rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, atN_nat (by omega),
      show (18446744073709551594 : Word).toNat = 18446744073709551594 from rfl,
      show (1 : Word).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [if_neg e, width, if_neg first]
  rfl

theorem stride (leaf i : Nat) : offset leaf i + width i = offset leaf (i+1) := by
  unfold width offset
  split <;> omega

theorem mark_bounds (hl : leaf < 412) (hi : i < 22) :
    945*leaf ≤ mark leaf i s ∧ mark leaf i s < 945*(leaf+1) ∧ mark leaf i s < 412*945 := by
  unfold mark width offset
  split <;> omega

def Checks (p m : Word) : Prop :=
  accessValid (p+8) 8 = true ∧ m+8 ≠ p+16 ∧ m+8 ≠ p ∧ accessValid (m+8) 8 = true ∧
  accessValid p 8 = true ∧ m ≠ p+16 ∧ accessValid m 8 = true ∧ accessValid (p+16) 8 = true

theorem checks {k : Nat} (hi : i < 22) (hk : k < 412*945) :
    Checks (atN (0x70a80 + 24*i)) (low k) := by
  have add8 (x : Nat) : atN x + 8 = atN (x+8) := plus x 8
  have add16 (x : Nat) : atN x + 16 = atN (x+16) := plus x 16
  simp only [Checks, low, add8, add16]
  refine ⟨valid8 (by omega) (by omega), ?_, ?_, valid8 (by omega) (by omega),
    valid8 (by omega) (by omega), ?_, valid8 (by omega) (by omega), valid8 (by omega) (by omega)⟩
  all_goals rw [ne_eq, BitVec.toNat_eq, atN_nat (by omega), atN_nat (by omega)]; omega

theorem data (hi : i < 22) (hl : leaf < 412)
    (mem : Frame entry s 0x70a80 (0x70a80 + 24*i)) :
    s.getMem (atN (0x42000 + 8*i)) = digit entry i ∧
    s.getMem (low (mark leaf i entry)) = (value leaf i entry).first ∧
    s.getMem (low (mark leaf i entry)+8) = (value leaf i entry).second ∧
    (s.getWord32 (high (mark leaf i entry))).zeroExtend 64 = (value leaf i entry).third := by
  have hk := (mark_bounds (s := entry) hl hi).2.2
  refine ⟨mem _ (.inl ?_), mem _ (.inr ?_), mem _ (.inr ?_), ?_⟩
  · rw [atN_nat (by omega)]
    omega
  · rw [low, atN_nat (by omega)]
    omega
  · rw [low, show (8 : Word) = atN 8 from rfl, plus, atN_nat (by omega)]
    omega
  · unfold MachineState.getWord32
    rw [mem _ (.inr ?_)]
    · rfl
    · rw [alignToDword_toNat, high, atN_nat (by omega)]
      omega

end Alias29.U2752.Signer.Scan.Reveal.Top
