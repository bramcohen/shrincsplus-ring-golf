import Alias29Query
import Alias29StartBase

/-! §3.4. One ordinary verifier chain. This is an independent RV64
reference routine, with the one-node packet and node reduction of
`Alias29TreeFold.htChainM`. It uses no image or parameter tables.
The layer, tree, leaf, digit, starting step and step count are inputs. -/

namespace Alias29.U2752.ChainDigit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
set_option autoImplicit false
set_option maxRecDepth 6000

abbrev Node := BitVec 129

structure Address where
  layer : Nat
  tree : Nat
  leaf : Nat
  digit : Nat

def high (x : Node) : Nat := if x.getLsbD 128 then 1 else 0

def Address.low (p : Address) : Nat :=
  p.layer % 16 * 2^12 + p.leaf % 4096 * 2^16 + p.digit % 32 * 2^28

def Address.header (p : Address) (st : Nat) : Word :=
  BitVec.ofNat 64 (p.low + st * 2^33)

/-- `packHdr0` with tag and kind zero and a singleton high mask.
Only the first eight words are read. -/
def Address.words (p : Address) (st : Nat) (x : Node) : Nat → Word
  | 0 => BitVec.ofNat 64 (p.low + st % 128 * 2^33 + high x % 2^24 * 2^40)
  | 1 => BitVec.ofNat 64 p.tree
  | 2 => x.extractLsb' 0 64
  | 3 => x.extractLsb' 64 64
  | _ => 0

def Address.query (p : Address) (st : Nat) (x : Node) := mkQuery 1 le_rfl (p.words st x)

theorem header_init (p : Address) {st : Nat} (h : st < 128) :
    BitVec.ofNat 64 p.low + (BitVec.ofNat 64 st <<< (33 : Nat)) = p.header st := by
  have e : BitVec.ofNat 64 st <<< (33 : Nat) = BitVec.ofNat 64 (st * 2^33) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq,
      BitVec.toNat_ofNat]
  rw [e, bv_ofNat_add]
  rfl

theorem header_step (p : Address) (st : Nat) :
    p.header st + 0x200000000#64 = p.header (st+1) := by
  unfold Address.header
  rw [Nat.succ_mul, ← Nat.add_assoc]
  exact bv_ofNat_add _ _

theorem header_word (p : Address) {st : Nat} (h : st < 128) (x : Node) :
    p.header st ||| (BitVec.ofNat 64 (high x) <<< (40 : Nat)) = p.words st x 0 := by
  rw [Address.header, Address.words, Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt (show high x < 2^24 by unfold high; split <;> decide)]
  exact bv_or_shift_eq_add (by unfold Address.low; omega) (by decide)
    (by unfold high; split <;> decide)

def advance (a : BitVec 256) : Node :=
  BitVec.ofNat 129 ((a.extractLsb' 0 121).toNat + (a.extractLsb' 128 64).toNat % 131 * 2^121)

/-- The low 121 bits are retained. The reduced byte straddles two
registers, with its top bit going into the next query's high mask. -/
theorem limbs (a : BitVec 256) :
    let q := rv64_remu (a.extractLsb' 128 64) 131#64
    (advance a).extractLsb' 0 64 = a.extractLsb' 0 64 ∧
    (advance a).extractLsb' 64 64 =
      (((a.extractLsb' 64 64) <<< (7 : Nat)) >>> (7 : Nat)) ||| (q <<< (57 : Nat)) ∧
    BitVec.ofNat 64 (high (advance a)) = q >>> (7 : Nat) := by
  intro q
  have hq : q.toNat = (a.extractLsb' 128 64).toNat % 131 :=
    rv64_remu_toNat _ _ (by decide)
  have low := (a.extractLsb' 0 121).isLt
  have val : (advance a).toNat = (a.extractLsb' 0 121).toNat + q.toNat * 2^121 := by
    rw [advance, BitVec.toNat_ofNat, hq, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, val]
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, val, BitVec.toNat_or,
      bv_shl_shr_toNat _ _ (by decide), BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      show q.toNat * 2^57 % 2^64 = q.toNat % 128 * 2^57 by omega,
      ← Nat.shiftLeft_eq (q.toNat % 128), nat_lor_eq_add_of_shift (Nat.mod_lt _ (by decide))]
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
      pow_zero, Nat.div_one]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, high, BitVec.getLsbD, val,
      Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    rw [show ((a.extractLsb' 0 121).toNat + q.toNat * 2^121) / 2^128 = q.toNat / 128 by omega]
    rcases show q.toNat / 128 = 0 ∨ q.toNat / 128 = 1 by omega with e|e <;>
      rw [show 2^7 = (128 : Nat) by rfl, e] <;> rfl

def ideal (p : Address) : Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, x => pure x
  | st, n+1, x => do
    let a ← hQuery (p.query st x)
    ideal p (st+1) n (advance a)

/-- Save the node in x6, x7 and x31. Set the HASH arguments, store
the tree and padding once, and form the running header in x13.
x29 holds the radix and x30 the header increment. -/
def setup : List (BitVec 32) := [
  0x00050313, 0x00058393, 0x00060f93, 0x00001537, 0x04000593, 0x04050613,
  0x00000293, 0x00e53423, 0x02053023, 0x02053423, 0x02053823, 0x02053c23,
  0x08300e93, 0x00100f13, 0x021f1f13, 0x02179893, 0x011686b3]

/-- Insert bit 128 and store the three varying packet words. -/
def pack : List (BitVec 32) := [
  0x028f9893, 0x0116e8b3, 0x01153023, 0x00653823, 0x00753c23]

/-- Load the answer, reduce it with REMU, and update both counters. -/
def update : List (BitVec 32) := [
  0x00063303, 0x00863383, 0x01063883, 0x03d8f8b3, 0x00739393, 0x0073d393,
  0x03989f93, 0x01f3e3b3, 0x0078df93, 0x01e686b3, 0xfff80813]

def finish : List (BitVec 32) := [0x00030513, 0x00038593, 0x000f8613]

/-- BEQ x16,x0,+76 skips to finish. JAL x0,-72 returns to BEQ. -/
def code : List (BitVec 32) :=
  setup ++ [0x04080663] ++ pack ++ [0x73] ++ update ++ [0xfb9ff06f] ++ finish ++ [0x8067]

abbrev initRun.res : Result := eval% ((symRun {} setup 0x1000#64 18).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem initRun : (symRun {} setup 0x1000#64 18) = some initRun.res := Eq.refl (some initRun.res)
#print axioms initRun
abbrev pre.res : Result := eval% ((symRun {} pack 0x1000#64 6).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem pre : (symRun {} pack 0x1000#64 6) = some pre.res := Eq.refl (some pre.res)
#print axioms pre
abbrev post.res : Result := eval% ((symRun {} update 0x1000#64 12).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem post : (symRun {} update 0x1000#64 12) = some post.res := Eq.refl (some post.res)
#print axioms post
abbrev outRun.res : Result := eval% ((symRun {} finish 0x1000#64 4).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem outRun : (symRun {} finish 0x1000#64 4) = some outRun.res := Eq.refl (some outRun.res)
#print axioms outRun

theorem counts : initRun.res.steps = 17 ∧ initRun.res.cycles = 17 ∧
    pre.res.steps = 5 ∧ pre.res.cycles = 5 ∧ post.res.steps = 11 ∧ post.res.cycles = 14 ∧
    outRun.res.steps = 3 ∧ outRun.res.cycles = 3 ∧ code.length = 40 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms header_init
#print axioms header_step
#print axioms header_word
#print axioms limbs
#print axioms counts
end Alias29.U2752.ChainDigit
