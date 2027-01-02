import KeygenImageChecks
import SignImage2752

/-! The shared HT3 call and packet setup in the 2,752-byte key generator
and signer. Both images use the same stubs from generators/ht3_image_2752.py,
although the leaf implementations differ. -/

namespace Alias29.U2752.TopCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

def enterCode : List (BitVec 32) :=
  [0x000b21b7, 0x0011b023, 0x00b1b423, 0x5f0000ef,
   0x000b21b7, 0x00100413, 0x0081a823, 0x00000293, 0x00002537,
   0x04000593, 0x04050613, 0x0081b403, 0x00853423]

def exitCode : List (BitVec 32) :=
  [0x00039463, 0xee0d18e3, 0x0008b603, 0x0088b683, 0x00093783,
   0x00893803, 0x00100513, 0x0180006f, 0x00000613, 0x00000693,
   0x00000793, 0x00000813, 0x00000513, 0x0001b083, 0x00008067]

structure Code (im : Image) (base : Word) : Prop where
  enter : CodeAt im base enterCode
  exit : CodeAt im (base + 0x5c0) exitCode

theorem keygen : Code Keygen.Image2752.image 0x1148 :=
  ⟨CodeAt.sub Keygen.Image2752.tree_at 0 13 (by decide),
   CodeAt.sub Keygen.Image2752.tree_at 368 15 (by decide)⟩

theorem signer : Code Signer.image 0x5808 :=
  ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,
   CodeAt.of_take (by decide) (by decide) (by decide) rfl⟩

abbrev save.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r3 := (.c 0xb2000#64) }, [(⟨none, 0xb2008#64⟩, (.reg .x11)), (⟨none, 0xb2000#64⟩, (.reg .x1))], []⟩, (.c 0x100c#64), .fuel, 3, 3⟩
theorem save : (symRun {} (enterCode.take 3) 0x1000 3) = some save.res := by rfl
abbrev setup.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.c 0xb2008#64))
  ⟨⟨{ RegFile.init with r3 := (.c 0xb2000#64), r5 := (.c 0#64), r8 := e0, r10 := (.c 0x2000#64), r11 := (.c 64#64), r12 := (.c 0x2040#64) }, [(⟨none, 0x2008#64⟩, e0), (⟨none, 0xb2010#64⟩, (.bin (.st .w 0) (.ld (.c 0xb2010#64)) (.c 1#64)))], []⟩, (.c 0x1024#64), .fuel, 9, 9⟩
theorem setup : (symRun {} (enterCode.drop 4) 0x1000 9) = some setup.res := by rfl

variable {im : Image} {base : Word} {s t : MachineState}

/-- The control area saves the caller's link and tree index before the
call into leaves. All other memory, including the seed words, survives. -/
structure Leaves (base : Word) (s t : MachineState) : Prop where
  pc : t.pc = base + 0x5fc
  ra : t.getReg .x1 = base + 0x10
  control : t.getReg .x3 = 0xb2000
  regs : RegsPreserved [.x1,.x3] s t
  saved : t.getMem 0xb2000 = s.getReg .x1
  index : t.getMem 0xb2008 = s.getReg .x11
  frame : ∀ a, a ≠ 0xb2000 → a ≠ 0xb2008 → t.getMem a = s.getMem a

theorem Code.call (c : Code im base) (pc : s.pc = base) :
    ∃ t, Steps im s 4 4 t ∧ Leaves base s t := by
  let u := save.res.st.toState s (base + 12)
  have pre : CodeAt im base (enterCode.take 3) := by
    simpa only [Nat.mul_zero, BitVec.add_zero, List.drop_zero] using
      CodeAt.sub c.enter 0 3 (by decide)
  have front : Steps im s 3 3 u := by
    have run := symRun_reloc save rfl pre s pc True.intro
    rw [show save.res.pc.eval s = 0x1000#64 + 12 from rfl, bv_reloc_pc0] at run
    exact run
  have jal : fetch im u = some (.base (.JAL .x1 0x5f0)) :=
    (CodeAt.fetch_at c.enter 3 _ rfl u rfl).trans rfl
  refine ⟨_, front.trans (Steps.of_jal_ra jal), ?_, ?_, rfl, ?_, rfl, rfl, ?_⟩
  · change base + 12 + signExtend21 0x5f0 = _
    rw [BitVec.add_assoc]; rfl
  · change base + 12 + 4 = _
    rw [BitVec.add_assoc]; rfl
  · have keep : RegsPreserved [.x1,.x3] s u :=
      SymState.regsPreserved (st := save.res.st) (by decide) s _
    intro r hr
    refine Eq.trans ?_ (keep r hr)
    cases r <;> first | rfl | exact absurd hr (by decide)
  · intro a h₀ h₁
    change (if a = 0xb2008 then s.getReg .x11 else
      if a = 0xb2000 then s.getReg .x1 else s.getMem a) = _
    rw [if_neg h₁, if_neg h₀]

/-- The high 128 bits of the supplied key at leaf entry, assembled
in the same order as the two RV64 loads. -/
theorem Leaves.seed {sk : SecretKey} (out : Leaves base s t) (key : readBuffer s 0 32 = sk) :
    t.getMem 24 ++ t.getMem 16 = sk.extractLsb' 128 128 := by
  have words := (Pack.read_iff s 0 4 sk (by decide) (by decide)).mp key
  have hi : s.getMem 24 = sk.extractLsb' 192 64 := words 3 (by decide)
  have lo : s.getMem 16 = sk.extractLsb' 128 64 := words 2 (by decide)
  rw [out.frame 24 (by decide) (by decide), out.frame 16 (by decide) (by decide),
    hi, lo, BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]

/-- From the actual keygen loader to the first leaf instruction, including
the two stores and both calls. -/
theorem keygen_leaves (sg vf : Image) (sk : SecretKey) :
    let s := initialState (submission Keygen.Image2752.image sg vf) .keygen sk
    ∃ u t, Steps Keygen.Image2752.image s 12 12 t ∧
      Keygen.Invocation Keygen.Image2752.image 300 sk s u ∧ Leaves 0x1148 u t ∧
      t.getMem 0xb2000 = 0x1020 ∧ t.getMem 0xb2008 = 0 ∧ t.getReg .x11 = 0 := by
  obtain ⟨u, run, inv, here⟩ := Keygen.Image2752.start sg vf sk
  obtain ⟨t, jump, out⟩ := keygen.call here
  exact ⟨u, t, run.trans jump, inv, out, out.saved.trans inv.ret, out.index.trans inv.index,
    (out.regs _ (by decide)).trans inv.index⟩

/-- The packet setup restores the control pointer and loads the tree
index from memory. It writes the 32-bit root cap and one packet word. -/
structure Ports (base : Word) (s t : MachineState) : Prop where
  pc : t.pc = base + 0x34
  control : t.getReg .x3 = 0xb2000
  mode : t.getReg .x5 = 0
  index : t.getReg .x8 = s.getMem 0xb2008
  src : t.getReg .x10 = 0x2000
  size : t.getReg .x11 = 64
  dst : t.getReg .x12 = 0x2040
  regs : RegsPreserved [.x3,.x5,.x8,.x10,.x11,.x12] s t
  cap : t.getMem 0xb2010 = replaceWord32 (s.getMem 0xb2010) 0 1
  packet : t.getMem 0x2008 = s.getMem 0xb2008
  frame : ∀ a, a ≠ 0xb2010 → a ≠ 0x2008 → t.getMem a = s.getMem a

theorem Code.ports (c : Code im base) (pc : s.pc = base + 0x10) :
    ∃ t, Steps im s 9 9 t ∧ Ports base s t := by
  have body : CodeAt im (base + 0x10) (enterCode.drop 4) := CodeAt.sub c.enter 4 9 (by decide)
  have run := symRun_reloc setup rfl body s pc True.intro
  rw [show setup.res.pc.eval s = 0x1000#64 + 36 from rfl, bv_reloc_pc] at run
  refine ⟨_, run, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_⟩
  · exact SymState.regsPreserved (st := setup.res.st) (by decide) s _
  · intro a h₀ h₁
    change (if a = 0x2008 then s.getMem 0xb2008 else
      if a = 0xb2010 then replaceWord32 (s.getMem 0xb2010) 0 1 else s.getMem a) = _
    rw [if_neg h₁, if_neg h₀]

#print axioms keygen
#print axioms signer
#print axioms Code.call
#print axioms Leaves.seed
#print axioms keygen_leaves
#print axioms Code.ports
end Alias29.U2752.TopCall
