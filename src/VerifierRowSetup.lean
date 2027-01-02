import VerifierForward2752

/-! The sibling half of a verifier ring row. At PC 7040 the current
node is saved and the decoded sibling mark is loaded. The digit byte
determines whether to start the sibling calls or go directly to order. -/
namespace Alias29.U2752.Verifier.RingSibling
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run slot slot_nat)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1100000

structure Label where
  lo : Word
  mid : Word
  hi : Word

def node (s : MachineState) : Label := ⟨s.getReg .x13, s.getReg .x14, s.getReg .x15⟩
def saved (s : MachineState) : Label := ⟨s.getReg .x20, s.getReg .x21, s.getReg .x22⟩
def peer (s : MachineState) : Label := ⟨s.getReg .x16, s.getReg .x17, s.getReg .x18⟩

def address (i : Nat) := BitVec.ofNat 64 (8192 + 32*(i+1))

def mark (s : MachineState) (i : Nat) : Label :=
  ⟨s.getMem (address i), s.getMem (address i + 8), s.getMem (address i + 16)⟩

def column (w : Word) := extractHalfword w 1
def digit (w : Word) := (extractByte w 6).toNat
def direction (w : Word) := extractByte w 4

def baseTag (i : Nat) (w : Word) :=
  (BitVec.ofNat 64 i <<< (26 : Nat)) + ((column w).zeroExtend 64 <<< (14 : Nat)) + 256

def tag (i : Nat) (w : Word) (n : Nat) := baseTag i w + BitVec.ofNat 64 (256*n)

theorem tag_zero (i : Nat) (w : Word) : tag i w 0 = baseTag i w := by
  simp [tag]

theorem tag_nat {i : Nat} (hi : i < 46) (w : Word) (n : Nat) (hn : n < 256) :
    (tag i w n).toNat = i * 2^26 + (column w).toNat * 2^14 + 256 + 256*n := by
  have := (column w).isLt
  simp only [tag, baseTag, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
    BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.shiftLeft_eq, show (256 : Word).toNat = 256 from rfl]
  rw [Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show (column w).toNat < 2^64 by omega),
    Nat.mod_eq_of_lt (show i * 2^26 < 2^64 by omega),
    Nat.mod_eq_of_lt (show (column w).toNat * 2^14 < 2^64 by omega)]
  omega

theorem after_base {i : Nat} (hi : i < 46) (w : Word) {n : Nat} (hn : n < 256) :
    (baseTag i w).ult (tag i w n) = true ↔ 0 < n := by
  have h := tag_nat hi w 0 (by decide)
  rw [tag_zero] at h
  rw [BitVec.ult, decide_eq_true_eq, h, tag_nat hi w n hn]
  omega

structure Pointers (s : MachineState) (i : Nat) : Prop where
  row : s.getReg .x8 = slot i
  index : s.getReg .x9 = BitVec.ofNat 64 i
  sibling : s.getReg .x19 = address i

def branch (n : Nat) : Word := if n = 0 then 7200 else 7100

structure Loaded (s t : MachineState) (i : Nat) : Prop where
  pc : t.pc = branch (digit (s.getMem (slot i)))
  current : node t = mark s i
  original : saved t = node s
  base : t.getReg .x29 = baseTag i (s.getMem (slot i))
  serial : t.getReg .x28 = tag i (s.getMem (slot i)) (digit (s.getMem (slot i)))
  regs : RegsPreserved [.x6,.x13,.x14,.x15,.x20,.x21,.x22,.x28,.x29] s t
  mem : ∀ p, t.getMem p = s.getMem p

abbrev load.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.reg .x8))
  let e1 : E := (.un (.ld .bu 6) e0)
  let e2 : E := (.bin .sll e1 (.c 8#64))
  let e3 : E := (.bin .sll (.reg .x9) (.c 26#64))
  let e4 : E := (.un (.ld .hu 2) e0)
  let e5 : E := (.bin .sll e4 (.c 14#64))
  let e6 : E := (.bin .add e3 e5)
  let e7 : E := (.bin .add e6 (.c 0x100#64))
  let e8 : E := (.bin .add e7 e2)
  ⟨⟨{ RegFile.init with r6 := e2, r13 := (.ld (.reg .x19)), r14 := (.ld (.bin .add (.reg .x19) (.c 8#64))), r15 := (.ld (.bin .add (.reg .x19) (.c 16#64))), r20 := (.reg .x13), r21 := (.reg .x14), r22 := (.reg .x15), r28 := e8, r29 := e7 }, [], [.valid ⟨(some (.reg .x8)), 6#64⟩ 1, .align8 (.reg .x8), .valid ⟨(some (.reg .x8)), 2#64⟩ 2, .valid ⟨(some (.reg .x19)), 16#64⟩ 8, .valid ⟨(some (.reg .x19)), 8#64⟩ 8, .valid ⟨(some (.reg .x19)), 0#64⟩ 8]⟩, (.ite .eq e8 e7 (.c 0x1c20#64) (.c 0x1bbc#64)), .branch, 15, 15⟩
theorem load : (symRun {} (part 136 15) (pc 136) 15) = some load.res := by rfl

private theorem valid : ∀ j : Fin 46,
    accessValid (slot j.val + 6) 1 = true ∧ (slot j.val).toNat % 8 = 0 ∧
    accessValid (slot j.val + 2) 2 = true ∧ accessValid (address j.val + 16) 8 = true ∧
    accessValid (address j.val + 8) 8 = true ∧ accessValid (address j.val + 0) 8 = true := by
  decide +kernel

private theorem pre {s : MachineState} {i : Nat} (p : Pointers s i) (hi : i < 46) :
    load.res.obligs s := by
  simp only [Result.obligs,load.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,p.row,p.sibling]
  exact valid ⟨i,hi⟩

private theorem lane (w : Word) :
    (extractByte w 6).zeroExtend 64 <<< (8 : Nat) = BitVec.ofNat 64 (256 * digit w) := by
  apply BitVec.eq_of_toNat_eq
  have := (extractByte w 6).isLt
  simp only [digit,BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq,BitVec.toNat_ofNat]
  omega

theorem setup {s : MachineState} {i : Nat} (hp : s.pc = 7040) (p : Pointers s i) (hi : i < 46) :
    ∃ t, Steps image s 15 15 t ∧ Loaded s t i := by
  have steps := run 136 15 load (by decide) s hp (pre p hi)
  let t := load.res.toState s
  let w := s.getMem (slot i)
  have b : t.getReg .x29 = baseTag i w := by
    change (s.getReg .x9 <<< (26 : Nat)) +
      ((extractHalfword (s.getMem (s.getReg .x8)) 1).zeroExtend 64 <<< (14 : Nat)) + 256 = _
    rw [p.index,p.row]
    rfl
  have a : t.getReg .x28 = tag i w (digit w) := by
    change t.getReg .x29 + ((extractByte (s.getMem (s.getReg .x8)) 6).zeroExtend 64
      <<< (8 : Nat)) = _
    rw [b,p.row,lane]
    rfl
  refine ⟨t,steps,?_,?_,rfl,b,a,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · change (if t.getReg .x28 == t.getReg .x29 then 7200 else 7100) = branch (digit w)
    simp only [a,b,beq_iff_eq]
    by_cases zero : digit w = 0
    · rw [branch, zero, tag_zero, if_pos rfl, if_pos rfl]
    · have gt := (after_base hi w (n := digit w) (extractByte w 6).isLt).mpr
        (Nat.pos_of_ne_zero zero)
      rw [branch, if_neg zero, if_neg]
      intro eq
      rw [eq, BitVec.ult, decide_eq_true_eq] at gt
      exact Nat.lt_irrefl _ gt
  · change Label.mk (s.getMem (s.getReg .x19)) (s.getMem (s.getReg .x19 + 8))
      (s.getMem (s.getReg .x19 + 16)) = _
    rw [p.sibling]
    rfl

#print axioms tag_nat
#print axioms setup
end Alias29.U2752.Verifier.RingSibling
