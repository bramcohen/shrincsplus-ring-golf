import RankProductMath

/-! §3.4. Public RV64 reference scan of a pair of 436-word tables.
The two row bases are independent, and may coincide for identical rows.
x6 holds eight times the target sum, as in VerificationRankTests. -/

namespace Alias29.U2752.RankProduct
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Rank.WordScan
set_option autoImplicit false
set_option maxRecDepth 6000

def ptr (a i : Nat) := BitVec.ofNat 64 (a + 8*i)

structure Stored (s : MachineState) (base : Nat) (t : Table) : Prop where
  aligned : base % 8 = 0
  fits : base + 8*436 ≤ MEMORY_BYTES
  word : ∀ i (h : i < 436), s.getMem (ptr base i) = t[i]

structure Tables (s : MachineState) (a b : Nat) (l r : Table) : Prop where
  x8 : s.getReg .x8 = BitVec.ofNat 64 a
  x9 : s.getReg .x9 = BitVec.ofNat 64 b
  left : Stored s a l
  right : Stored s b r

variable {s : MachineState} {a i : Nat} {l : Table}

theorem Stored.valid (t : Stored s a l) (h : i < 436) : accessValid (ptr a i) 8 = true := by
  obtain ⟨align, fit, _⟩ := t
  apply accessValid_of_nat
  all_goals
    unfold MEMORY_BYTES at *
    rw [ptr, bv_ofNat_toNat_of_lt (by omega)]
    omega

theorem Stored.load (t : Stored s a l) {w : W} (h : i < 436) (eq : w.toNat = i) :
    s.getMem (ptr a i) = lookup l w := by
  subst i
  exact (t.word _ h).trans (dif_pos h).symm

theorem Stored.base (t : Stored s a l) (h : i < 436) :
    ptr a i = BitVec.ofNat 64 a ↔ i = 0 := by
  have fit := t.fits
  unfold MEMORY_BYTES at fit
  rw [← BitVec.toNat_inj, ptr, bv_ofNat_toNat_of_lt (by omega),
    bv_ofNat_toNat_of_lt (by omega)]
  omega

theorem ptr_next (a i : Nat) : ptr a i + 8#64 = ptr a (i+1) := by
  rw [ptr, ptr, Nat.mul_succ, ← Nat.add_assoc, BitVec.ofNat_add (a+8*i) 8]

theorem ptr_prev (a i : Nat) : ptr a (i+1) + 0xfffffffffffffff8#64 = ptr a i := by
  rw [← ptr_next, BitVec.add_assoc, show 8#64 + 0xfffffffffffffff8#64 = 0#64 by decide,
    BitVec.add_zero]

theorem offset (a : Nat) (w : W) (h : w.toNat < 436) :
    (ptr a w.toNat - BitVec.ofNat 64 a) >>> (3 : Nat) = w := by
  rw [ptr, BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega)]
  omega

/-- x13 and x14 walk the left and right tables in opposite directions.
Jump to the right load before the first comparison. -/
def setup : List (BitVec 32) := [0x00040693, 0x00648733, 0x02c0006f]

/-- LD, MUL, MULHU, SLTU and ADD prepare the unsigned comparison.
BLTU at offset 32 branches over the subtraction and gate on a hit. -/
def test : List (BitVec 32) := [0x0006b783, 0x02c78833, 0x02c7b8b3, 0x01053933, 0x012888b3]
def skip : List (BitVec 32) := [0x41050533, 0x411585b3, 0x00868693, 0xff870713]

/-- Load the prospective divisor even in the final bucket. The BNE at
offset 56 branches to the product only while the right index is positive. -/
def gate : List (BitVec 32) := [0x00073603]
def finish : List (BitVec 32) := [0x408686b3, 0x40970733, 0x0036d693, 0x00375713]

def code := setup ++ test ++ [0x0115ee63] ++ skip ++ gate ++ [0xfc971ae3] ++ finish

abbrev setupRun.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r13 := (.reg .x8), r14 := (.bin .add (.reg .x9) (.reg .x6)) }, [], []⟩, (.c 0x1034#64), .jump, 3, 3⟩
theorem setupRun : (symRun {} setup 0x1000#64 4) = some setupRun.res := by rfl
abbrev testRun.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.reg .x13))
  let e1 : E := (.bin .mul e0 (.reg .x12))
  let e2 : E := (.bin .sltu (.reg .x10) e1)
  ⟨⟨{ RegFile.init with r15 := e0, r16 := e1, r17 := (.bin .add (.bin .mulhu e0 (.reg .x12)) e2), r18 := e2 }, [], [.valid ⟨(some (.reg .x13)), 0#64⟩ 8]⟩, (.c 0x1014#64), .endOfCode, 5, 11⟩
theorem testRun : (symRun {} test 0x1000#64 6) = some testRun.res := by rfl
abbrev skipRun.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r10 := (.bin .sub (.reg .x10) (.reg .x16)), r11 := (.bin .sub (.reg .x11) (.reg .x17)), r13 := (.bin .add (.reg .x13) (.c 8#64)), r14 := (.bin .add (.reg .x14) (.c 0xfffffffffffffff8#64)) }, [], []⟩, (.c 0x1010#64), .endOfCode, 4, 4⟩
theorem skipRun : (symRun {} skip 0x1000#64 5) = some skipRun.res := by rfl
abbrev gateRun.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r12 := (.ld (.reg .x14)) }, [], [.valid ⟨(some (.reg .x14)), 0#64⟩ 8]⟩, (.c 0x1004#64), .endOfCode, 1, 1⟩
theorem gateRun : (symRun {} gate 0x1000#64 2) = some gateRun.res := by rfl
abbrev finishRun.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r13 := (.bin .srl (.bin .sub (.reg .x13) (.reg .x8)) (.c 3#64)), r14 := (.bin .srl (.bin .sub (.reg .x14) (.reg .x9)) (.c 3#64)) }, [], []⟩, (.c 0x1010#64), .endOfCode, 4, 4⟩
theorem finishRun : (symRun {} finish 0x1000#64 5) = some finishRun.res := by rfl

def clobber : List Reg := [.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18]

structure Frame (s u : MachineState) : Prop where
  regs : RegsPreserved clobber s u
  mem : ∀ w, u.getMem w = s.getMem w

structure Live (s u : MachineState) (a b : Nat) (i : W) (k : Nat) (z : Wide) : Prop
    extends Frame s u where
  left : u.getReg .x13 = ptr a i.toNat
  right : u.getReg .x14 = ptr b k
  lower : u.getReg .x10 = lo z
  upper : u.getReg .x11 = hi z

/-- Inputs to residual division and the two half decoders. -/
structure Output (s u : MachineState) (v : W) (r : Table) (p : W × Wide) : Prop
    extends Frame s u where
  pc : u.pc = s.pc + 76#64
  lower : u.getReg .x10 = lo p.2
  upper : u.getReg .x11 = hi p.2
  divisor : u.getReg .x12 = lookup r (v-p.1)
  left : u.getReg .x13 = p.1
  right : u.getReg .x14 = v-p.1

#print axioms Stored.valid
#print axioms Stored.load
#print axioms Stored.base
#print axioms ptr_next
#print axioms ptr_prev
#print axioms offset
end Alias29.U2752.RankProduct
