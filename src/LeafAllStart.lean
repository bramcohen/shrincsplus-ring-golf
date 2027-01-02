import LeafAllRun

/-! The handoff from the HT3 group PRF to the first leaf. -/

namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1000000

variable {m : Mode} {s t : MachineState} {g : Nat}

def limbs (g : Nat) := 8*(LeafMark.size g + 1)
def conversionSteps (g : Nat) := (10+45*limbs g)*digits g + 1
def conversionCycles (g : Nat) := (10+66*limbs g)*digits g + 1
def conversionRegs := Reg.x12 :: LeafPoly.coefRegs

structure CoeffEntry (m : Mode) (s : MachineState) (g : Nat) : Prop extends
    LeafPoly.Entry s (signed m) (limbs g) (digits g) where
  dst : s.getReg .x3 = triples (12*g)
  leaf : s.getReg .x4 = BitVec.ofNat 64 (12*g)
  mode : s.getReg .x5 = 0
  leaves : s.getReg .x7 = BitVec.ofNat 64 (LeafMark.size g)
  len : s.getReg .x11 = 64
  offset : s.getReg .x27 = 0

structure Converted (m : Mode) (s t : MachineState) (g : Nat) : Prop where
  first : Entry m t g 0
  regs : RegsPreserved conversionRegs s t
  frame : ∀ p, LeafPoly.OutsideCoeffs p → t.getMem p = s.getMem p
  words : t.mem = LeafPoly.convert (limbs g) (digits g) 0 s.mem

private theorem set_output {sign : Bool} (pc : s.pc = LeafPoly.coefficient sign + 60)
    (src : s.getReg .x10 = 0x2000) :
    Steps (LeafPoly.image sign) s 1 1 ((s.setReg .x12 0x2040).setPC (LeafPoly.leaf sign)) := by
  have f : fetch (LeafPoly.image sign) s = some (.base (.ADDI .x12 .x10 64)) :=
    (CodeAt.fetch_at (LeafPoly.coef_at sign) 15 0x04050613 rfl s pc).trans rfl
  refine .step f ?_ (.refl _)
  rw [classify_sound (m := .alu .x12 .add (.reg .x10) (.imm 64)) rfl, Micro.exec,
    BinOp.eval, Src.eval, Src.eval, pc, src]
  cases sign <;> rfl

/-- The final output-port instruction is included. No assumption about
the PRF bytes or the contents of the coefficient array is required. -/
theorem convert (e : CoeffEntry m s g) :
    ∃ t, Steps m.image s (conversionSteps g) (conversionCycles g) t ∧ Converted m s t g := by
  obtain ⟨pos, bound⟩ := digit_range g
  have lengths : 0 < limbs g ∧ limbs g ≤ 104 := by unfold limbs LeafMark.size; omega
  have pc : s.pc = LeafPoly.coefPC (signed m) (digits g) := by
    rw [LeafPoly.coefPC, if_neg pos.ne']
    exact e.pc
  obtain ⟨u, run, stop, regs, top, frame, data⟩ := LeafPoly.convert_run (i := 0) (digits g)
    (by omega) lengths.1 lengths.2 pc e.start e.count e.answers e.toConstants
  rw [Nat.zero_add] at top
  have port := set_output stop ((regs _ (by decide)).trans e.src)
  let t := (u.setReg .x12 0x2040).setPC (LeafPoly.leaf (signed m))
  have keep : RegsPreserved [.x12] u t := by
    intro x hx
    have ne : Reg.x12 ≠ x := by rintro rfl; exact hx (by decide)
    exact MachineState.getReg_setReg_ne _ _ _ _ ne
  have kept : RegsPreserved conversionRegs s t := regs.trans keep (by decide) (by decide)
  have trace := run.trans port
  rw [image_eq] at trace
  exact ⟨t, trace, ⟨leaf_eq m, ⟨(kept _ (by decide)).trans e.mode,
    (kept _ (by decide)).trans e.src, (kept _ (by decide)).trans e.len, rfl,
    (kept _ (by decide)).trans e.radix⟩, (keep _ (by decide)).trans top,
    (kept _ (by decide)).trans e.dst, (kept _ (by decide)).trans e.leaf,
    (kept _ (by decide)).trans e.leaves, (kept _ (by decide)).trans e.offset⟩,
    kept, frame, data⟩

end Alias29.U2752.LeafAll
