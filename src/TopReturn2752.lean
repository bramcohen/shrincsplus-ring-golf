import TopCall2752

/-! The no-callback HT3 offer in both 2,752-byte images. A selected pair
comes from the two live slot addresses. A miss clears all four limbs.
The common return reloads the caller's link before JALR. -/

namespace Alias29.U2752.TopCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Startup
open Keygen.RootPackets (Pair Nodes)
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 800000

variable {im : Image} {base ra : Word} {s t : MachineState}

def offerCost (s : MachineState) : Nat := if s.getReg .x7 = 0 then 2 else 1

def offerPC (base : Word) (s : MachineState) :=
  if s.getReg .x7 = 0 ∧ s.getReg .x26 ≠ 0 then base + 0x4b4 else base + 0x5c8

/-- Only a zero x7 with a nonzero x26 takes the branch back to batch.
All other offers reach the selected-pair loads. -/
theorem Code.offer (c : Code im base) (pc : s.pc = base + 0x5c0) :
    Steps im s (offerCost s) (offerCost s) (s.setPC (offerPC base s)) := by
  have op : fetch im s = some (.base (.BNE .x7 .x0 8)) :=
    (CodeAt.fetch_at c.exit 0 _ rfl s (by rw [Nat.mul_zero, BitVec.add_zero]; exact pc)).trans rfl
  by_cases first : s.getReg .x7 = 0
  · let v := s.setPC (base + 0x5c4)
    have step : ordinaryStep s (.base (.BNE .x7 .x0 8)) = some v := by
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true,
        bne_iff_ne, show s.getReg .x0 = 0 from rfl, if_neg (not_not.mpr first), pc,
        BitVec.add_assoc]
      rfl
    have next : fetch im v = some (.base (.BNE .x26 .x0 (BitVec.ofInt 13 (-272)))) :=
      (CodeAt.fetch_at c.exit 1 _ rfl v (by rw [BitVec.add_assoc]; rfl)).trans rfl
    have second : ordinaryStep v (.base (.BNE .x26 .x0 (BitVec.ofInt 13 (-272)))) =
        some (s.setPC (offerPC base s)) := by
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true,
        bne_iff_ne, show v.getReg .x0 = 0 from rfl, show v.getReg .x26 = s.getReg .x26 from rfl,
        show v.pc = base + 0x5c4 from rfl, BitVec.add_assoc, offerPC, first, true_and]
      split <;> rfl
    rw [offerCost, if_pos first]
    exact .step op step (.step next second (.refl _))
  · have step : ordinaryStep s (.base (.BNE .x7 .x0 8)) =
        some (s.setPC (offerPC base s)) := by
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true,
        bne_iff_ne, show s.getReg .x0 = 0 from rfl, if_pos first, pc, BitVec.add_assoc,
        offerPC, first, false_and, if_false]
      rfl
    rw [offerCost, if_neg first]
    exact .step op step (.refl _)

structure Saved (s : MachineState) (ra : Word) : Prop where
  ctrl : s.getReg .x3 = 0xb2000
  link : s.getMem 0xb2000 = ra

/-- The first two saved words need only survive the leaves and subsequent
tree computation until their respective loads. -/
theorem Ports.saved (p : Ports base s t) (link : s.getMem 0xb2000 = ra) : Saved t ra :=
  ⟨p.control, (p.frame _ (by decide) (by decide)).trans link⟩

def restored (s : MachineState) (ra : Word) :=
  (s.setReg .x1 ra).setPC (ra &&& ~~~1#64)

theorem Code.restore (c : Code im base) (pc : s.pc = base + 0x5f4) (saved : Saved s ra) :
    Steps im s 2 2 (restored s ra) := by
  let v := (s.setReg .x1 ra).setPC (base + 0x5f8)
  have op : fetch im s = some (.base (.LD .x1 .x3 0)) :=
    (CodeAt.fetch_at c.exit 13 _ rfl s (by rw [BitVec.add_assoc]; exact pc)).trans rfl
  have load : ordinaryStep s (.base (.LD .x1 .x3 0)) = some v := by
    rw [classify_sound (m := .load .d .x1 .x3 0#64) rfl, Micro.exec, saved.ctrl, BitVec.add_zero,
      LoadKind.width, if_pos (by decide), LoadKind.read, saved.link, pc, BitVec.add_assoc]
    rfl
  have jump := Steps.of_ret c.exit 14 rfl v (by rw [BitVec.add_assoc]; rfl)
  exact .step op load jump

/-- Both aligned 64-bit loads from a slot are valid. -/
def Fits (a : Word) := accessValid a 8 = true ∧ accessValid (a+8) 8 = true

theorem fits_of_bounds {a : Word} (align : a.toNat % 8 = 0)
    (bound : a.toNat + 16 ≤ MEMORY_BYTES) : Fits a := by
  unfold MEMORY_BYTES at bound
  have next : (a+8).toNat = a.toNat + 8 := by
    rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact ⟨accessValid_of_nat _ _ (by unfold MEMORY_BYTES; omega) align,
    accessValid_of_nat _ _ (by unfold MEMORY_BYTES; omega) (by omega)⟩

def node (s : MachineState) (r : Reg) : Node :=
  s.getMem (s.getReg r + 8) ++ s.getMem (s.getReg r)

def pair (s : MachineState) : Pair := (node s .x17, node s .x18)

private theorem low (s : MachineState) (r : Reg) :
    nodeLo0 (node s r) = s.getMem (s.getReg r) := BitVec.extractLsb'_append_eq_right

private theorem high (s : MachineState) (r : Reg) :
    nodeLo1 (node s r) = s.getMem (s.getReg r + 8) := by
  rw [nodeLo1, node, BitVec.extractLsb'_append_eq_of_le (by decide)]
  exact BitVec.extractLsb'_eq_self

def changed : List Reg := [.x1,.x10,.x12,.x13,.x15,.x16]

structure Returned (s t : MachineState) (ra status : Word) (p : Pair) : Prop where
  pc : t.pc = ra &&& ~~~1#64
  ret : t.getReg .x1 = ra
  flag : t.getReg .x10 = status
  limbs : Nodes t p
  regs : RegsPreserved changed s t
  mem : t.mem = s.mem

private theorem restore_regs (keep : RegsPreserved changed s t) :
    RegsPreserved changed s (restored t ra) := by
  intro r hr
  have diff : r ≠ .x1 := fun e => hr (by rw [e]; decide)
  rw [restored, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ diff.symm]
  exact keep r hr

abbrev loadPair.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r10 := (.c 1#64), r12 := (.ld (.reg .x17)), r13 := (.ld (.bin .add (.reg .x17) (.c 8#64))), r15 := (.ld (.reg .x18)), r16 := (.ld (.bin .add (.reg .x18) (.c 8#64))) }, [], [.valid ⟨(some (.reg .x18)), 8#64⟩ 8, .valid ⟨(some (.reg .x18)), 0#64⟩ 8, .valid ⟨(some (.reg .x17)), 8#64⟩ 8, .valid ⟨(some (.reg .x17)), 0#64⟩ 8]⟩, (.c 0x102c#64), .jump, 6, 6⟩
theorem loadPair : (symRun {} ((exitCode.drop 2).take 6) 0x1000 6) = some loadPair.res := by rfl
abbrev zeroPair.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r10 := (.c 0#64), r12 := (.c 0#64), r13 := (.c 0#64), r15 := (.c 0#64), r16 := (.c 0#64) }, [], []⟩, (.c 0x1014#64), .fuel, 5, 5⟩
theorem zeroPair : (symRun {} ((exitCode.drop 8).take 5) 0x1000 5) = some zeroPair.res := by rfl

theorem Code.selected (c : Code im base) (pc : s.pc = base + 0x5c8) (saved : Saved s ra)
    (left : Fits (s.getReg .x17)) (right : Fits (s.getReg .x18)) :
    ∃ t, Steps im s 8 8 t ∧ Returned s t ra 1 (pair s) := by
  let v := loadPair.res.st.toState s (base + 0x5f4)
  have run : Steps im s 6 6 v := by
    have body := CodeAt.sub c.exit 2 6 (by decide)
    rw [BitVec.add_assoc] at body
    have exec := symRun_reloc loadPair rfl body s pc (by
      simp only [Result.obligs, loadPair.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        BitVec.add_zero]
      exact ⟨right.2, right.1, left.2, left.1⟩)
    rw [show loadPair.res.pc.eval s = 0x1000#64 + 44 from rfl, bv_reloc_pc,
      BitVec.add_assoc] at exec
    exact exec
  have jump := c.restore (s := v) rfl (ra := ra) ⟨saved.ctrl, saved.link⟩
  refine ⟨_, run.trans jump, rfl, rfl, rfl, ?_, restore_regs ?_, rfl⟩
  · unfold pair
    constructor <;> simp only [low, high] <;> rfl
  · exact SymState.regsPreserved (st := loadPair.res.st) (by decide) s _

theorem Code.miss (c : Code im base) (pc : s.pc = base + 0x5e0) (saved : Saved s ra) :
    ∃ t, Steps im s 7 7 t ∧ Returned s t ra 0 (0,0) := by
  let v := zeroPair.res.st.toState s (base + 0x5f4)
  have body := CodeAt.sub c.exit 8 5 (by decide)
  rw [BitVec.add_assoc] at body
  have run : Steps im s 5 5 v := by
    have exec := symRun_reloc zeroPair rfl body s pc True.intro
    rw [show zeroPair.res.pc.eval s = 0x1000#64 + 20 from rfl, bv_reloc_pc,
      BitVec.add_assoc] at exec
    exact exec
  have jump := c.restore (s := v) rfl (ra := ra) ⟨saved.ctrl, saved.link⟩
  refine ⟨_, run.trans jump, rfl, rfl, rfl, ⟨rfl,rfl,rfl,rfl⟩, restore_regs ?_, rfl⟩
  exact SymState.regsPreserved (st := zeroPair.res.st) (by decide) s _

/-- The complete path from a terminal offer through the indirect jump. -/
theorem Code.accept (c : Code im base) (pc : s.pc = base + 0x5c0)
    (done : ¬ (s.getReg .x7 = 0 ∧ s.getReg .x26 ≠ 0)) (saved : Saved s ra)
    (left : Fits (s.getReg .x17)) (right : Fits (s.getReg .x18)) :
    ∃ t, Steps im s (offerCost s + 8) (offerCost s + 8) t ∧ Returned s t ra 1 (pair s) := by
  have first := c.offer pc
  rw [offerPC, if_neg done] at first
  obtain ⟨t, last, out⟩ := c.selected (s := s.setPC (base + 0x5c8)) (ra := ra)
    rfl ⟨saved.ctrl, saved.link⟩ left right
  exact ⟨t, first.trans last, out.pc, out.ret, out.flag, out.limbs, out.regs, out.mem⟩

/-- The successful path stops at the terminal offer. A nonterminal
offer goes back to batch and belongs to the tree computation. -/
def Terminal (base : Word) (s : MachineState) : Option Pair → Prop
  | none => s.pc = base + 0x5e0
  | some p => s.pc = base + 0x5c0 ∧ ¬ (s.getReg .x7 = 0 ∧ s.getReg .x26 ≠ 0) ∧
      Fits (s.getReg .x17) ∧ Fits (s.getReg .x18) ∧ pair s = p

theorem Code.finish (c : Code im base) {x : Option Pair}
    (stop : Terminal base s x) (saved : Saved s ra) :
    ∃ t k, Steps im s k k t ∧ k ≤ 10 ∧
      Returned s t ra (if x.isSome then 1 else 0) (x.getD (0,0)) := by
  cases x with
  | none =>
    obtain ⟨t, run, out⟩ := c.miss stop saved
    exact ⟨t, 7, run, by decide, out⟩
  | some p =>
    obtain ⟨pc, done, left, right, rfl⟩ := stop
    obtain ⟨t, run, out⟩ := c.accept pc done saved left right
    exact ⟨t, _, run, by unfold offerCost; split <;> decide, out⟩

/-- The signer's caller can branch on the status while retaining both
slot pointers, its persistent state pointer and the complete memory. -/
theorem signer_return {x : Option Pair}
    (stop : Terminal 0x5808 s x) (saved : Saved s 0x1010) :
    ∃ t k, Steps Signer.image s k k t ∧ k ≤ 10 ∧ t.pc = 0x1010 ∧
      t.getReg .x10 = (if x.isSome then 1 else 0) ∧ Nodes t (x.getD (0,0)) ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x17 = s.getReg .x17 ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.mem = s.mem := by
  obtain ⟨t, k, run, le, out⟩ := signer.finish stop saved
  exact ⟨t, k, run, le, out.pc, out.flag, out.limbs, out.regs _ (by decide),
    out.regs _ (by decide), out.regs _ (by decide), out.mem⟩

private theorem prepend {sub : Submission} {p : OracleComp HashSpec PublicKey} {n k d a : Nat}
    (front : Steps (sub.image .keygen) s k d t) (tail : Keygen.FinalPath sub t p n a) :
    Keygen.FinalPath sub s p n (d+a) := by
  cases tail with
  | finish st le out => exact .finish (front.trans st) (Nat.add_le_add_left le _) out
  | hash st le op mode args input one next =>
    refine .hash (front.trans st) (Nat.add_le_add_left le _) op mode args input one ?_
    simpa only [Nat.add_sub_add_left] using next

/-- Keygen issues the three root queries on the two memory values just
loaded and reaches the successful HALT. The allowance excludes HALT. -/
theorem keygen_selected (sg vf : Image) (pc : s.pc = 0x1710) (saved : Saved s 0x1020)
    (left : Fits (s.getReg .x17)) (right : Fits (s.getReg .x18)) :
    Keygen.FinalPath (submission Keygen.Image2752.image sg vf) s
      (Alias29.Images.Pk.root (pair s)) 3 102 := by
  obtain ⟨t, st, out⟩ := keygen.selected pc saved left right
  exact prepend st (Keygen.Image2752.finish sg vf t _ out.pc out.limbs)

/-- The keygen fallback uses the same root calculation on two zero nodes. -/
theorem keygen_miss (sg vf : Image) (pc : s.pc = 0x1728) (saved : Saved s 0x1020) :
    Keygen.FinalPath (submission Keygen.Image2752.image sg vf) s
      (Alias29.Images.Pk.root (0,0)) 3 101 := by
  obtain ⟨t, st, out⟩ := keygen.miss pc saved
  exact prepend st (Keygen.Image2752.finish sg vf t _ out.pc out.limbs)

private theorem widen {sub : Submission} {p : OracleComp HashSpec PublicKey} {n a b : Nat}
    (path : Keygen.FinalPath sub s p n a) (room : a ≤ b) :
    Keygen.FinalPath sub s p n b := by
  induction path generalizing b with
  | finish st le out => exact .finish st (le.trans room) out
  | hash st le op mode args input one _ ih =>
    exact .hash st (le.trans room) op mode args input one
      (fun z => ih z (Nat.sub_le_sub_right room _))

/-- Reduce the concrete keygen path to the simulation from the first
leaf to the terminal offer or miss. The entry costs 12 cycles. Reserve
10 for the offer and return, then 94 for the existing three-call path.
The final ECALL is charged separately by Keygen.Local. -/
theorem keygen_local (sg vf : Image) (sk : SecretKey)
    (tree : SecretKey → OracleComp HashSpec (Option Pair)) (blocks aux : Nat)
    (body : ∀ u t, Keygen.Invocation Keygen.Image2752.image 300 sk
      (initialState (submission Keygen.Image2752.image sg vf) .keygen sk) u →
      Leaves 0x1148 u t →
      SimRun Keygen.Image2752.image t (tree sk) (130*blocks + aux) (fun z x cost =>
        cost.blocks ≤ blocks ∧ cost.cycles ≤ 130*cost.blocks + aux ∧
        Terminal 0x1148 z x ∧ Saved z 0x1020)) :
    Keygen.Local (submission Keygen.Image2752.image sg vf) ⟨12,blocks,aux,104⟩
      ⟨tree,(0,0),Alias29.Images.Pk.root⟩ sk := by
  obtain ⟨u, t, run, inv, leaves, _⟩ := keygen_leaves sg vf sk
  refine ⟨t, 12, 12, run, le_rfl, (body u t inv leaves).conseq le_rfl ?_⟩
  rintro z x cost ⟨count, cycles, stop, saved⟩ _
  obtain ⟨v, k, tail, bound, out⟩ := keygen.finish stop saved
  have path := Keygen.Image2752.finish sg vf v _ out.pc out.limbs
  exact ⟨count, cycles, widen (prepend tail path) (show k + 94 ≤ 104 by omega)⟩

#print axioms Code.offer
#print axioms Ports.saved
#print axioms Code.restore
#print axioms fits_of_bounds
#print axioms Code.selected
#print axioms Code.miss
#print axioms Code.accept
#print axioms Code.finish
#print axioms signer_return
#print axioms keygen_selected
#print axioms keygen_miss
#print axioms keygen_local
end Alias29.U2752.TopCall
