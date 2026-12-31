import PathMergeWalk

/-! §3.4. A counted RV64 path loop sharing a single copy of the
one-block merge. Each record is five aligned words outside the HASH
scratch area. The caller supplies the unpacked siblings, header words,
direction bits, initial node and length. -/

namespace Alias29.U2752.PathLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open PathMerge
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 600000

abbrev Node := BitVec 129
structure Row where
  header : BitVec 40
  tree : Word
  sibling : Node

def Row.pair (r : Row) (j : Nat) (x : Node) : Pair :=
  if j % 2 = 0 then ⟨r.header, r.tree, x, r.sibling⟩
  else ⟨r.header, r.tree, r.sibling, x⟩

/-- Both the running node and its sibling can have bit 128 set.
Subsequent parent nodes have this bit clear. -/
def Current (s : MachineState) (x : Node) :=
  s.getReg .x10 = x.extractLsb' 0 64 ∧ s.getReg .x11 = x.extractLsb' 64 64 ∧
  s.getReg .x12 = BitVec.ofNat 64 (high x)

structure Stored (s : MachineState) (ptr : Word) (r : Row) : Prop where
  aligned : ptr.toNat % 8 = 0
  past : 4192 ≤ ptr.toNat
  room : ptr.toNat + 40 ≤ MEMORY_BYTES
  header : s.getMem ptr = BitVec.ofNat 64 r.header.toNat
  tree : s.getMem (ptr+8) = r.tree
  lo : s.getMem (ptr+16) = r.sibling.extractLsb' 0 64
  hi : s.getMem (ptr+24) = r.sibling.extractLsb' 64 64
  bit : s.getMem (ptr+32) = BitVec.ofNat 64 (high r.sibling)

def Rows (s : MachineState) : Word → List Row → Prop
  | _, [] => True
  | ptr, r :: rs => Stored s ptr r ∧ Rows s (ptr+40) rs

def scratch : List Reg :=
  [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x19,.x20]

structure Kept (s t : MachineState) : Prop where
  regs : RegsPreserved scratch s t
  mem : ∀ a : Word, a.toNat < 4096 ∨ 4192 ≤ a.toNat → t.getMem a = s.getMem a

variable {s t u : MachineState} {ptr : Word} {r : Row} {rs : List Row}

theorem Kept.trans (a : Kept s t) (b : Kept t u) : Kept s u :=
  ⟨fun i hi => (b.regs i hi).trans (a.regs i hi),
    fun p hp => (b.mem p hp).trans (a.mem p hp)⟩

theorem Stored.offset (h : Stored s ptr r) (o : Word) (b : o.toNat ≤ 32) :
    (ptr+o).toNat = ptr.toNat + o.toNat := by
  have := h.room
  unfold MEMORY_BYTES at this
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]

theorem Stored.valid (h : Stored s ptr r) {o : Word} (b : o.toNat ≤ 32)
    (a : o.toNat % 8 = 0) : accessValid (ptr+o) 8 = true := by
  have := h.room
  have := h.aligned
  apply accessValid_of_nat
  all_goals rw [h.offset o b]; omega

theorem Stored.keep (h : Stored s ptr r) (f : Kept s t) : Stored t ptr r := by
  have eq (o : Word) (b : o.toNat ≤ 32) : t.getMem (ptr+o) = s.getMem (ptr+o) :=
    f.mem _ (Or.inr (by rw [h.offset o b]; exact h.past.trans (Nat.le_add_right _ _)))
  exact ⟨h.aligned,h.past,h.room,(f.mem _ (.inr h.past)).trans h.header,
    (eq _ (by decide)).trans h.tree, (eq _ (by decide)).trans h.lo,
    (eq _ (by decide)).trans h.hi, (eq _ (by decide)).trans h.bit⟩

theorem Rows.keep (h : Rows s ptr rs) (f : Kept s t) : Rows t ptr rs := by
  induction rs generalizing ptr with
  | nil => trivial
  | cons r rs ih =>
    rw [Rows] at h ⊢
    exact ⟨h.1.keep f, ih h.2⟩

/-- Preserve the old node in x12–14, load the record and advance x18.
The old low bit in x6 selects the order while x19 advances. -/
def readRow : List (BitVec 32) := [
  0x00060713, 0x00058693, 0x00050613, 0x00093503, 0x00893583, 0x01093783,
  0x01893803, 0x02093883, 0x02890913, 0x0019f313, 0x0019d993]

def swap : List (BitVec 32) := [
  0x00060313, 0x00078613, 0x00030793, 0x00068313, 0x00080693, 0x00030813,
  0x00070313, 0x00088713, 0x00030893]

/-- BEQ skips the exchange. JAL reaches the preceding merge routine.
ADDI and BNE implement the final count test. -/
def body := readRow ++ [0x02030463] ++ swap ++ [0xf39ff0ef, 0xfffa0a13, 0xfa0a12e3]
def program := PathMerge.code ++ body

structure Layout (im : Image) (pc : Word) : Prop where
  merge : CodeAt im (pc + signExtend21 (BitVec.ofNat 21 (2^21-116))) PathMerge.code
  loop : CodeAt im pc body

theorem layout {im : Image} {base : Word} (hc : CodeAt im base program) :
    Layout im (base + 116) := by
  have sub := CodeAt.sub hc 0 29 (by decide)
  rw [Nat.mul_zero, BitVec.add_zero] at sub
  constructor
  · rw [BitVec.add_assoc, show (116:Word) + signExtend21 (BitVec.ofNat 21 (2^21-116)) = 0#64
      from rfl, BitVec.add_zero]
    exact sub
  · exact CodeAt.sub hc 29 24 (by decide)

abbrev reader.res : Result := eval% ((symRun {} readRow 0x1000#64 12).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem reader : (symRun {} readRow 0x1000#64 12) = some reader.res := Eq.refl (some reader.res)
#print axioms reader
abbrev flip.res : Result := eval% ((symRun {} swap 0x1000#64 10).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem flip : (symRun {} swap 0x1000#64 10) = some flip.res := Eq.refl (some flip.res)
#print axioms flip

theorem size : program.length = 53 ∧ reader.res.steps = 11 ∧ reader.res.cycles = 11 ∧
    flip.res.steps = 9 ∧ flip.res.cycles = 9 := ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms layout
#print axioms Rows.keep
#print axioms size
end Alias29.U2752.PathLoop
