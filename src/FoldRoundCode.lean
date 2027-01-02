import Alias29Query
import Alias29StartBase

/-! §3.4. A public RV64 reference round for an absorbing chain.
Use the three-node `wireFold` packet and the 72-byte `PairBlk` layout
of Alias29TreeFold. The caller chooses the pair and initializes its
template. The old image, tables and `foldIx` are not dependencies. -/

namespace Alias29.U2752.FoldRound
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
set_option autoImplicit false
set_option maxRecDepth 6000

abbrev Node := BitVec 129
abbrev Pair := Node × Node

def high (x : Node) : Nat := if x.getLsbD 128 then 1 else 0

/-- Register representation, including the upper bound on the third limb. -/
structure Represents (lo mid hi : Word) (x : Node) : Prop where
  bound : hi.toNat < 2
  value : x.toNat = lo.toNat + mid.toNat * 2^64 + hi.toNat * 2^128

theorem Represents.parts {lo mid hi : Word} {x : Node} (h : Represents lo mid hi x) :
    lo = x.extractLsb' 0 64 ∧ mid = x.extractLsb' 64 64 ∧ hi = BitVec.ofNat 64 (high x) := by
  obtain ⟨small, val⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq
  · rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    omega
  · rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  · rw [high, BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.one_and_eq_mod_two, show x.toNat / 2^128 = hi.toNat by omega]
    rcases show hi.toNat = 0 ∨ hi.toNat = 1 by omega with e|e <;> rw [e] <;> rfl

def result (a : BitVec 256) : Node :=
  BitVec.ofNat 129 ((a.extractLsb' 0 121).toNat + (a.extractLsb' 128 64).toNat % 131 * 2^121)

/-- The third answer word reduced modulo 131 straddles the upper limbs. -/
theorem result_rep (a : BitVec 256) :
    let q := rv64_remu (a.extractLsb' 128 64) 131#64
    Represents (a.extractLsb' 0 64)
      ((((a.extractLsb' 64 64) <<< (7 : Nat)) >>> (7 : Nat)) ||| (q <<< (57 : Nat)))
      (q >>> (7 : Nat)) (result a) := by
  intro q
  have hq : q.toNat = (a.extractLsb' 128 64).toNat % 131 :=
    rv64_remu_toNat _ _ (by decide)
  constructor
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  · rw [BitVec.toNat_or, bv_shl_shr_toNat _ _ (by decide), BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, show q.toNat * 2^57 % 2^64 = q.toNat % 128 * 2^57 by omega,
      ← Nat.shiftLeft_eq (q.toNat % 128), nat_lor_eq_add_of_shift (Nat.mod_lt _ (by decide)),
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, result, BitVec.toNat_ofNat]
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one] at *
    omega

structure Address where
  layer : Nat
  tree : Nat
  leaf : Nat
  digit : Nat

def Address.low (p : Address) : Nat :=
  p.layer % 16 * 2^12 + p.leaf % 4096 * 2^16 + p.digit % 32 * 2^28

def Address.header (p : Address) (st : Nat) : Word :=
  BitVec.ofNat 64 (p.low + st * 2^33)

def mask (t : Pair) : Word := BitVec.ofNat 64 ((high t.1 + 2*high t.2) * 2^41)

/-- The high bits are in live, left, right order at header bits 40–42.
Each node contributes two further words in that same order. -/
def Address.words (p : Address) (st : Nat) (x : Node) (t : Pair) : Nat → Word
  | 0 => BitVec.ofNat 64 (p.low + st % 128 * 2^33 +
      (high x + 2*high t.1 + 4*high t.2) % 2^24 * 2^40)
  | 1 => BitVec.ofNat 64 p.tree
  | 2 => x.extractLsb' 0 64
  | 3 => x.extractLsb' 64 64
  | 4 => t.1.extractLsb' 0 64
  | 5 => t.1.extractLsb' 64 64
  | 6 => t.2.extractLsb' 0 64
  | 7 => t.2.extractLsb' 64 64
  | _ => 0

def Address.query (p : Address) (st : Nat) (x : Node) (t : Pair) :=
  mkQuery 1 le_rfl (p.words st x t)

theorem header_word (p : Address) {st : Nat} (h : st < 128) (x : Node) (t : Pair) :
    p.header st ||| (mask t ||| (BitVec.ofNat 64 (high x) <<< (40 : Nat))) =
      p.words st x t 0 := by
  have bits : mask t ||| (BitVec.ofNat 64 (high x) <<< (40 : Nat)) =
      BitVec.ofNat 64 (high x + 2*high t.1 + 4*high t.2) <<< (40 : Nat) := by
    unfold mask high
    split <;> split <;> split <;> decide
  have small : high x + 2*high t.1 + 4*high t.2 < 8 := by
    unfold high
    split <;> split <;> split <;> decide
  rw [bits, Address.header, Address.words, Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt (show high x + 2*high t.1 + 4*high t.2 < 2^24 by omega)]
  exact bv_or_shift_eq_add (by unfold Address.low; omega) (by decide) (by omega)

def slot (k off : Nat) : Word := BitVec.ofNat 64 (0x3600 + 72*k + off)

/-- The fixed words of one supplied pair. The query starts at offset 8.
The old public pair area holds ten slots, enough for 7 + 3 pairs. -/
structure Template (s : MachineState) (k tree : Nat) (t : Pair) : Prop where
  bits : s.getMem (slot k 0) = mask t
  indexWord : s.getMem (slot k 16) = BitVec.ofNat 64 tree
  left0 : s.getMem (slot k 40) = t.1.extractLsb' 0 64
  left1 : s.getMem (slot k 48) = t.1.extractLsb' 64 64
  right0 : s.getMem (slot k 56) = t.2.extractLsb' 0 64
  right1 : s.getMem (slot k 64) = t.2.extractLsb' 64 64

/-- Load the high mask from -8(x10), insert the live bit and header,
then store the three live words at 0, 16 and 24 relative to x10. -/
def pack : List (BitVec 32) := [
  0xff853883, 0x028f9e13, 0x01c8e8b3, 0x0116e8b3, 0x01153023, 0x00653823, 0x00753c23]

/-- Without a row, x16 counts rounds. With a row it points one
halfword past the next selector, reaching the row base at zero. -/
def counter (row : Option Word) (n : Nat) : Word :=
  match row with
  | none => BitVec.ofNat 64 n
  | some base => base + BitVec.ofNat 64 (2*n)

def decrement (row : Option Word) : Word :=
  match row with
  | none => 0xffffffffffffffff
  | some _ => 0xfffffffffffffffe

theorem counter_step (row : Option Word) (n : Nat) :
    counter row (n+1) + decrement row = counter row n := by
  cases row with
  | none =>
    rw [counter, counter, ← bv_ofNat_add, BitVec.add_assoc,
      show BitVec.ofNat 64 1 + decrement none = 0#64 by decide, BitVec.add_zero]
  | some base =>
    rw [counter, counter, Nat.mul_succ, ← bv_ofNat_add,
      BitVec.add_assoc base, BitVec.add_assoc,
      show BitVec.ofNat 64 2 + decrement (some base) = 0#64 by rw [decrement]; decide, BitVec.add_zero]

/-- The two programs differ only in the immediate of the final
ADDI x16,x16. Both use REMU with x29 and advance the header by x30. -/
def answer (row : Option Word) : List (BitVec 32) := [
  0x00063303, 0x00863383, 0x01063883, 0x03d8f8b3, 0x00739393, 0x0073d393,
  0x03989f93, 0x01f3e3b3, 0x0078df93, 0x01e686b3,
  if row.isSome then 0xffe80813 else 0xfff80813]

def body (row : Option Word) : List (BitVec 32) := pack ++ [0x73] ++ answer row

def update := answer none
def code := body none

abbrev pre.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x10) (.c 0xfffffffffffffff8#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .sll (.reg .x31) (.c 40#64))
  let e3 : E := (.bin .or e1 e2)
  let e4 : E := (.bin .or (.reg .x13) e3)
  ⟨⟨{ RegFile.init with r17 := e4, r28 := e2 }, [(⟨(some (.reg .x10)), 24#64⟩, (.reg .x7)), (⟨(some (.reg .x10)), 16#64⟩, (.reg .x6)), (⟨(some (.reg .x10)), 0#64⟩, e4)], [.valid ⟨(some (.reg .x10)), 24#64⟩ 8, .valid ⟨(some (.reg .x10)), 16#64⟩ 8, .valid ⟨(some (.reg .x10)), 0#64⟩ 8, .valid ⟨(some (.reg .x10)), 0xfffffffffffffff8#64⟩ 8]⟩, (.c 0x101c#64), .endOfCode, 7, 7⟩
theorem pre : (symRun {} pack 0x1000#64 8) = some pre.res := by rfl
abbrev post.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x12) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .remu e1 (.reg .x29))
  ⟨⟨{ RegFile.init with r6 := (.ld (.reg .x12)), r7 := (.bin .or (.bin .srl (.bin .sll (.ld (.bin .add (.reg .x12) (.c 8#64))) (.c 7#64)) (.c 7#64)) (.bin .sll e2 (.c 57#64))), r13 := (.bin .add (.reg .x13) (.reg .x30)), r16 := (.bin .add (.reg .x16) (.c 0xffffffffffffffff#64)), r17 := e2, r31 := (.bin .srl e2 (.c 7#64)) }, [], [.valid ⟨(some (.reg .x12)), 16#64⟩ 8, .valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 0#64⟩ 8]⟩, (.c 0x102c#64), .endOfCode, 11, 14⟩
theorem post : (symRun {} update 0x1000#64 12) = some post.res := by rfl
abbrev post2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x12) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .remu e1 (.reg .x29))
  ⟨⟨{ RegFile.init with r6 := (.ld (.reg .x12)), r7 := (.bin .or (.bin .srl (.bin .sll (.ld (.bin .add (.reg .x12) (.c 8#64))) (.c 7#64)) (.c 7#64)) (.bin .sll e2 (.c 57#64))), r13 := (.bin .add (.reg .x13) (.reg .x30)), r16 := (.bin .add (.reg .x16) (.c 0xfffffffffffffffe#64)), r17 := e2, r31 := (.bin .srl e2 (.c 7#64)) }, [], [.valid ⟨(some (.reg .x12)), 16#64⟩ 8, .valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 0#64⟩ 8]⟩, (.c 0x102c#64), .endOfCode, 11, 14⟩
theorem post2 : (symRun {} (answer (some 0)) 0x1000#64 12) = some post2.res := by rfl

/-- Share the symbolic state for the ten instructions before ADDI.
The symbolic executor checks both concrete encodings below. -/
def ending (row : Option Word) : Result :=
  { post.res with st.regs.r16 := .bin .add (.reg .x16) (.c (decrement row)) }

theorem answer_run (row : Option Word) :
    symRun {} (answer row) 0x1000#64 12 = some (ending row) := by
  cases row
  · exact post
  · exact post2

theorem counts : pre.res.steps = 7 ∧ pre.res.cycles = 7 ∧
    post.res.steps = 11 ∧ post.res.cycles = 14 ∧ code.length = 19 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

#print axioms Represents.parts
#print axioms result_rep
#print axioms header_word
#print axioms counter_step
#print axioms answer_run
#print axioms counts
end Alias29.U2752.FoldRound
