import TreeDirections
import Alias29StartBase

/-! A relocatable RV64 fragment to set up the path loop. x8 holds the
layer and x9 the leaf. x19 receives the compact position, x20 the slot
count. The three node registers and the packet pointer stay live. -/

namespace Alias29.U2752.TreeDirections
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 500000

/-- The four bytes, low first, are [64,120,64,39]. Each is one quarter
of the number of deep pairs in its layer. -/
def quarter (layer : Word) :=
  (0x27407840#64 >>> ((layer <<< 3).toNat % 64)) &&& 255#64

def pairs (layer : Word) := quarter layer <<< 2

/-- Adding 7 × 64 + 16 and taking the quotient by 64 gives [8,9,8,7]. -/
def deepCount (layer : Word) := (quarter layer + 464#64) >>> 6

def mask (layer leaf : Word) : Word :=
  (if BitVec.ult leaf (pairs layer <<< 1) then 1#64 else 0#64) + BitVec.allOnes 64

theorem parameters : ∀ i : Fin 4,
    let layer := BitVec.ofNat 64 i.val
    (pairs layer).toNat = Cycles.deep i.val ∧
    (pairs layer <<< 1).toNat = 2 * Cycles.deep i.val ∧
    deepCount layer = BitVec.ofNat 64 (VerifyPlan.depth i 0 - PathSlots.extra i.succ) ∧
    deepCount layer + BitVec.allOnes 64 =
      BitVec.ofNat 64 (VerifyPlan.depth i 1 - PathSlots.extra i.succ) := by
  decide +kernel

variable {i : Fin 4} {p : Nat}

private theorem small (hp : p < Alt131.N i.val) : p < 2^64 := by
  have := (geometry i).2.2.2.2.2
  omega

theorem computed (hp : p < Alt131.N i.val) :
    let layer := BitVec.ofNat 64 i.val
    let leaf := BitVec.ofNat 64 p
    let z := mask layer leaf
    leaf - (pairs layer &&& z) = BitVec.ofNat 64 (index i p) ∧
    deepCount layer + z = BitVec.ofNat 64 (count i p) := by
  obtain ⟨hd, ht, hl, hs⟩ := parameters i
  have hp64 := bv_ofNat_toNat_of_lt (small hp)
  simp only [mask, BitVec.ult_iff_lt, BitVec.lt_def, hp64, ht]
  by_cases h : p < 2 * Cycles.deep i.val
  · rw [if_pos h, show 1#64 + BitVec.allOnes 64 = 0#64 by rfl,
      BitVec.and_zero, BitVec.sub_zero, BitVec.add_zero, hl]
    simp [index, count, VerifyPlan.short, Nat.not_le.mpr h]
  have ge := Nat.le_of_not_gt h
  rw [if_neg h, BitVec.zero_add, BitVec.and_allOnes, hs]
  refine ⟨?_, by simp [count, VerifyPlan.short, ge]⟩
  have hlt : pairs (BitVec.ofNat 64 i.val) ≤ BitVec.ofNat 64 p := by
    rw [BitVec.le_def, hd, hp64]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le hlt, hd, hp64, bv_ofNat_toNat_of_lt
    ((index_le i p).trans_lt (small hp))]
  simp [index, ge]
  omega

/-- Pack the constants, select a byte and recover both deep parameters.
SLTU followed by ADDI -1 produces all ones precisely for shallow leaves.
Subtract the selected number of pairs from the position and add the mask
to the deep count. -/
def code : List (BitVec 32) := [
  0x274082b7, 0x84028293, 0x00341313, 0x0062d2b3,
  0x0ff2f293, 0x1d028a13, 0x006a5a13, 0x00229293,
  0x00129313, 0x0064b333, 0xfff30313, 0x0062f2b3,
  0x405489b3, 0x006a0a33]

abbrev init.res : Result := eval% ((symRun {} code 0x1000#64 15).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem init : (symRun {} code 0x1000#64 15) = some init.res := Eq.refl (some init.res)
#print axioms init

theorem counts : code.length = 14 ∧ init.res.steps = 14 ∧ init.res.cycles = 14 :=
  ⟨rfl, rfl, rfl⟩

def finish (s : MachineState) := init.res.st.toState s (s.pc + 56#64)

def clobber : List Reg := [.x5, .x6, .x19, .x20]

structure Output (s t : MachineState) (i : Fin 4) (p : Nat) : Prop where
  pc : t.pc = s.pc + 56#64
  compact : t.getReg .x19 = BitVec.ofNat 64 (index i p)
  merges : t.getReg .x20 = BitVec.ofNat 64 (count i p)
  low : t.getReg .x10 = s.getReg .x10
  mid : t.getReg .x11 = s.getReg .x11
  high : t.getReg .x12 = s.getReg .x12
  pointer : t.getReg .x18 = s.getReg .x18
  regs : RegsPreserved clobber s t
  mem : ∀ w, t.getMem w = s.getMem w

variable {s : MachineState} {im : Image}

theorem run (hc : CodeAt im s.pc code)
    (hp : p < Alt131.N i.val) (hl : s.getReg .x8 = BitVec.ofNat 64 i.val)
    (hx : s.getReg .x9 = BitVec.ofNat 64 p) :
    Steps im s 14 14 (finish s) ∧ Output s (finish s) i p := by
  have ok : init.res.obligs s := by simp [Result.obligs, init.res, Oblig.all]
  have steps := symRun_reloc init rfl hc s rfl ok
  rw [show init.res.pc.eval s = 0x1000#64 + 56#64 by rfl, bv_reloc_pc0] at steps
  refine ⟨steps, rfl, ?_, ?_, rfl, rfl, rfl, rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · change s.getReg .x9 - (pairs (s.getReg .x8) &&& mask (s.getReg .x8) (s.getReg .x9)) = _
    rw [hl, hx]
    exact (computed hp).1
  · change deepCount (s.getReg .x8) +
      (if BitVec.ult (s.getReg .x9) (pairs (s.getReg .x8) <<< 1) then 1#64 else 0#64) +
        BitVec.allOnes 64 = _
    rw [BitVec.add_assoc, hl, hx]
    exact (computed hp).2

/-- The path loop consumes one low bit and shifts once per merge. -/
def shift (w : Word) : Nat → Word
  | 0 => w
  | k+1 => shift w k >>> 1

variable {t : MachineState}

theorem Output.merges_nat (out : Output s t i p) : (t.getReg .x20).toNat = count i p := by
  rw [out.merges, bv_ofNat_toNat_of_lt ((count_range i p).2.trans_lt (by decide))]

theorem Output.shifted (out : Output s t i p) (hp : p < Alt131.N i.val) (k : Nat) :
    (shift (t.getReg .x19) k).toNat = current i p k := by
  induction k with
  | zero =>
    rw [shift, out.compact, bv_ofNat_toNat_of_lt ((index_le i p).trans_lt (small hp)),
      current, pow_zero, Nat.div_one]
  | succ k ih =>
    rw [shift, BitVec.toNat_ushiftRight, ih, Nat.shiftRight_eq_div_pow, next]

theorem Output.bit (out : Output s t i p) (hp : p < Alt131.N i.val) (k : Nat) :
    (shift (t.getReg .x19) k &&& 1#64).toNat = side i p k := by
  rw [BitVec.toNat_and, out.shifted hp, side]
  exact Nat.and_two_pow_sub_one_eq_mod _ 1

theorem Output.remaining (out : Output s t i p) (hp : p < Alt131.N i.val) :
    let u := shift (t.getReg .x19) (t.getReg .x20).toNat
    u.toNat = top i p ∧ u.toNat < 2^PathSlots.extra i.succ := by
  simp only [out.merges_nat, out.shifted hp]
  exact ⟨rfl, top_lt i hp⟩

namespace Example

def image : Image := ⟨code, []⟩

def start (i : Fin 4) (p : Nat) : MachineState where
  pc := 0x1000
  regs
    | .x8 => BitVec.ofNat 64 i.val
    | .x9 => BitVec.ofNat 64 p
    | _ => 0
  mem _ := 0

theorem steps (hp : p < Alt131.N i.val) :
    Steps image (start i p) 14 14 (finish (start i p)) ∧
      Output (start i p) (finish (start i p)) i p :=
  run (CodeAt.self code (by decide)) hp rfl rfl

/-- Computed x19, x20, low path bits and the top index. -/
def observed (i : Fin 4) (p : Nat) :=
  let u := finish (start i p)
  let w := u.getReg .x19
  let n := (u.getReg .x20).toNat
  (w.toNat, n, w.toNat % 2^n, (shift w n).toNat)

theorem boundaries :
    observed 0 511 = (511, 8, 255, 1) ∧
    observed 1 959 = (959, 9, 447, 1) ∧
    observed 1 960 = (480, 8, 224, 1) ∧
    observed 1 991 = (511, 8, 255, 1) ∧
    observed 2 511 = (511, 8, 255, 1) ∧
    observed 3 311 = (311, 7, 55, 2) ∧
    observed 3 312 = (156, 6, 28, 2) ∧
    observed 3 411 = (255, 6, 63, 3) := by decide +kernel

end Example
#print axioms parameters
#print axioms computed
#print axioms counts
#print axioms run
#print axioms Output.merges_nat
#print axioms Output.shifted
#print axioms Output.bit
#print axioms Output.remaining
#print axioms Example.steps
#print axioms Example.boundaries
end Alias29.U2752.TreeDirections
