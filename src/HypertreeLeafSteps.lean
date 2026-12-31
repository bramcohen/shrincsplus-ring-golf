import HypertreeLeafAnswer

/-! A straight-line conversion followed by a conditional exchange.
The layer, leaf number, sibling and parent address fields are caller
inputs. x12 points at the in-place answer in the leaf packet. -/

namespace Alias29.U2752.LeafAnswer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 640000

structure Site where
  layer : Fin 4
  leaf : Fin 4096
  header : BitVec 40
  tree : Word
  sibling : Node

def Site.even (p : Site) := index p.layer p.leaf.val % 2 = 0

instance (p : Site) : Decidable p.even := by unfold Site.even; infer_instance

def Site.left (p : Site) (a : Answer) := if p.even then node p.layer a else p.sibling
def Site.right (p : Site) (a : Answer) := if p.even then p.sibling else node p.layer a

def Low (s : MachineState) (x : Node) :=
  s.getReg .x12 = x.extractLsb' 0 64 ∧ s.getReg .x13 = x.extractLsb' 64 64 ∧
    s.getReg .x14 = BitVec.ofNat 64 (high x)

def High (s : MachineState) (x : Node) :=
  s.getReg .x15 = x.extractLsb' 0 64 ∧ s.getReg .x16 = x.extractLsb' 64 64 ∧
    s.getReg .x17 = BitVec.ofNat 64 (high x)

structure Input (s : MachineState) (p : Site) (a : Answer) : Prop where
  layer : s.getReg .x8 = BitVec.ofNat 64 p.layer.val
  leaf : s.getReg .x9 = BitVec.ofNat 64 p.leaf.val
  dest : s.getReg .x12 = 4112#64
  sibling : High s p.sibling
  head : s.getReg .x18 = BitVec.ofNat 64 p.header.toNat
  tree : s.getReg .x19 = p.tree
  lo : s.getMem 4112#64 = a.extractLsb' 0 64
  mid : s.getMem 4120#64 = a.extractLsb' 64 64
  rem : s.getMem 4128#64 = a.extractLsb' 128 64

def clobber : List Reg := [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28]

structure Common (s t : MachineState) (p : Site) : Prop where
  regs : RegsPreserved clobber s t
  mem : ∀ w, t.getMem w = s.getMem w
  head : t.getReg .x10 = BitVec.ofNat 64 p.header.toNat
  tree : t.getReg .x11 = p.tree

structure Output (s t : MachineState) (p : Site) (a : Answer) : Prop
    extends Common s t p where
  pc : t.pc = s.pc + 108#64
  left : Low t (p.left a)
  right : High t (p.right a)

/-- Read mask 6, load three words, form the node with REMU and two
shifts by the gap and one by its negation. Set up the pair header
and test the original leaf number. -/
def convert : List (BitVec 32) := [
  0x00600313, 0x00835333, 0x00137313, 0x00830313, 0x00863683, 0x01063383,
  0x00063603, 0x08300e13, 0x03c3f3b3, 0x006696b3, 0x0066d6b3, 0x40600333,
  0x006393b3, 0x0076e6b3, 0x00000713, 0x00090513, 0x00098593, 0x0014f313]

/-- The computed node has no bit 128. The sibling may have one. -/
def exchange : List (BitVec 32) := [
  0x00060313, 0x00078613, 0x00030793, 0x00068313, 0x00080693, 0x00030813, 0x00088713, 0x00000893]

def code := convert ++ [0x02030263] ++ exchange

abbrev pack.res : Result := eval% ((symRun {} convert 0x1000#64 19).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem pack : (symRun {} convert 0x1000#64 19) = some pack.res := Eq.refl (some pack.res)
#print axioms pack
abbrev flip.res : Result := eval% ((symRun {} exchange 0x1000#64 9).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem flip : (symRun {} exchange 0x1000#64 9) = some flip.res := Eq.refl (some flip.res)
#print axioms flip

theorem counts : pack.res.steps = 18 ∧ pack.res.cycles = 21 ∧
    flip.res.steps = 8 ∧ flip.res.cycles = 8 ∧ code.length = 27 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

def ready (s : MachineState) := pack.res.st.toState s (s.pc + 72#64)

variable {s t : MachineState} {p : Site} {a : Answer} {im : Image}

theorem prepare (hc : CodeAt im s.pc code) (h : Input s p a) :
    Steps im s 18 21 (ready s) := by
  have sub : CodeAt im s.pc convert := by
    have seg := CodeAt.sub hc 0 18 (by decide)
    rw [Nat.mul_zero, BitVec.add_zero] at seg
    exact seg
  have ok : pack.res.obligs s := by
    simp only [Result.obligs, pack.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.dest]
    decide
  have run := symRun_reloc pack rfl sub s rfl ok
  rw [show pack.res.pc.eval s = 0x1000#64 + 72#64 by rfl, bv_reloc_pc0] at run
  exact run

theorem prepared (h : Input s p a) :
    Common s (ready s) p ∧ Low (ready s) (node p.layer a) ∧ High (ready s) p.sibling := by
  obtain ⟨lo, hi⟩ := parts p.layer a
  refine ⟨⟨SymState.regsPreserved rfl s _, fun _ => rfl, h.head, h.tree⟩,
    ⟨?_, ?_, ?_⟩, h.sibling⟩
  · change s.getMem (s.getReg .x12) = _
    rw [h.dest, h.lo, lo]
  · change upper (gap (s.getReg .x8)) (s.getMem (s.getReg .x12 + 8))
      (s.getMem (s.getReg .x12 + 16)) = _
    rw [h.layer, h.dest, show 4112#64 + 8 = 4120#64 by rfl,
      show 4112#64 + 16 = 4128#64 by rfl, h.mid, h.rem, hi]
  · rw [high_zero]
    rfl

theorem direction (h : Input s p a) : ((ready s).getReg .x6 == 0#64) = true ↔ p.even := by
  change (s.getReg .x9 &&& 1#64 == 0#64) = true ↔ _
  rw [h.leaf, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_and,
    bv_ofNat_toNat_of_lt (by have := p.leaf.isLt; omega), Site.even, parity]
  change p.leaf.val &&& (2^1-1) = 0 ↔ _
  rw [Nat.and_two_pow_sub_one_eq_mod]

def branched (s : MachineState) (p : Site) :=
  (ready s).setPC (if p.even then s.pc + 108#64 else s.pc + 76#64)

theorem branch (hc : CodeAt im s.pc code) (h : Input s p a) :
    Steps im s 19 22 (branched s p) := by
  have op : fetch im (ready s) = some (.base (.BEQ .x6 .x0 36#13)) :=
    CodeAt.fetch_at hc 18 0x02030263#32 rfl _ rfl
  have step : ordinaryStep (ready s) (.base (.BEQ .x6 .x0 36#13)) = some (branched s p) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, branched,
      show (ready s).pc = s.pc + 72#64 by rfl, show (ready s).getReg .x0 = 0#64 by rfl,
      if_true, direction h, BitVec.add_assoc]
    by_cases e : p.even <;> simp [e]
    rfl
  exact (prepare hc h).trans (Steps.step op step (.refl _))

def extra (p : Site) := if p.even then 0 else 8

theorem run (hc : CodeAt im s.pc code) (h : Input s p a) :
    ∃ t, Steps im s (19 + extra p) (22 + extra p) t ∧ Output s t p a := by
  obtain ⟨fr, lo, hi⟩ := prepared h
  have done := branch hc h
  let u := branched s p
  by_cases e : p.even
  · rw [extra, if_pos e]
    refine ⟨u, done, ⟨⟨fr.regs, fr.mem, fr.head, fr.tree⟩, ?_, ?_, ?_⟩⟩
    · simp [u, branched, e, MachineState.setPC]
    · rw [Site.left, if_pos e]
      exact lo
    · rw [Site.right, if_pos e]
      exact hi
  · rw [extra, if_neg e]
    have sub : CodeAt im (s.pc + 76#64) exchange := CodeAt.sub hc 19 8 (by decide)
    have pc : u.pc = s.pc + 76#64 := by simp [u, branched, e, MachineState.setPC]
    have sw := symRun_reloc flip rfl sub u pc True.intro
    rw [show flip.res.pc.eval u = 4128#64 by rfl,
      bv_reloc_off s.pc 76#64 4128#64 108#64 (by decide)] at sw
    refine ⟨_, done.trans sw, ⟨⟨?_, fr.mem, fr.head, fr.tree⟩, rfl, ?_, ?_⟩⟩
    · have regs := SymState.regsPreserved (clob := clobber) (st := flip.res.st) rfl u
        (s.pc + 108#64)
      intro r hr
      exact (regs r hr).trans (fr.regs r hr)
    · rw [Site.left, if_neg e]
      exact hi
    · rw [Site.right, if_neg e]
      exact ⟨lo.1, lo.2.1, by rw [high_zero]; rfl⟩

/-- The join point is the same for both child orders. This segment can
be appended to a leaf stage even with a single worst-case allowance. -/
theorem segment (hc : CodeAt im s.pc code) (h : Input s p a) :
    Segment im (fun t => Output s t p a) s 0 30 := by
  obtain ⟨t, steps, out⟩ := run hc h
  have bound : 22 + extra p ≤ 30 := by unfold extra; split <;> decide
  exact .weaken (.steps steps (.next out)) le_rfl bound

#print axioms counts
#print axioms prepare
#print axioms prepared
#print axioms direction
#print axioms branch
#print axioms run
#print axioms segment
end Alias29.U2752.LeafAnswer
