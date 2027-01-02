import LeafAllLoop
import LeafMarkDispatch

namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
set_option autoImplicit false

set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

section
variable {m : Mode} {s t : MachineState} {h : Hash} {g j : Nat}

def digits (g : Nat) := 2 * LeafMark.size g + 1
def leafSteps (m : Mode) (g j : Nat) :=
  (if m = .sign then 10 else 2) + ((22 + 46 * digits g) * 22 + instructions m) + exitCost g j
def leafCycles (m : Mode) (g j : Nat) :=
  (if m = .sign then 13 else 2) +
    ((25 + 67 * digits g) * 22 + residual m + 923 * ORACLE_QUERY_RISCV_CYCLES) + exitCost g j

theorem digit_range (g : Nat) : 0 < digits g ∧ digits g ≤ 25 := by
  unfold digits LeafMark.size
  omega

structure Entry (m : Mode) (s : MachineState) (g j : Nat) : Prop where
  pc : s.pc = m.leaf
  ports : Ports s
  top : s.getReg .x8 = LeafPoly.coeff (digits g)
  dst : s.getReg .x3 = triples (12*g+j)
  leaf : s.getReg .x4 = BitVec.ofNat 64 (12*g+j)
  count : s.getReg .x7 = BitVec.ofNat 64 (LeafMark.size g)
  offset : s.getReg .x27 = BitVec.ofNat 64 j

def leafRegs : List Reg := [.x3,.x4,.x27,.x28] ++ loopRegs

def OutsideLeaf (m : Mode) (f : Nat) (p : Word) :=
  OutsideLoop m p ∧ (p.toNat < 0x80000 + 72*f ∨ 0x80000 + 72*(f+1) ≤ p.toNat)

structure Outcome (m : Mode) (h : Hash) (s t : MachineState) (g j : Nat) : Prop where
  start : Entry m s g j
  pc : t.pc = nextPC m g j (s.getReg .x1)
  regs : RegsPreserved leafRegs s t
  frame : ∀ p, OutsideLeaf m (12*g+j) p → t.getMem p = s.getMem p
  trace : ∃ u v, Via m h (12*g+j) (digits g) 0 u v ∧ Dispatched m v t g j

private theorem separate {f : Nat} (hf : f < 412) {p : Word} (far : OutsideLeaf m f p)
    (i : Nat) (hi : i < 9) : p ≠ triples f + BitVec.ofNat 64 (8*i) := by
  have out := far.2
  apply ne_of_apply_ne BitVec.toNat
  rw [BitVec.toNat_add, triples_nat hf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
    (show 8*i < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- All 923 HASH blocks, with exact costs for both actual images. -/
theorem run (e : Entry m s g j) (hj : j < LeafMark.size g) (h : Hash) :
    ∃ t, Runs m h s t (leafSteps m g j) (leafCycles m g j) 923 ∧ Outcome m h s t g j := by
  have hf : 12*g+j < 412 := by unfold LeafMark.size at hj; omega
  obtain ⟨u, seed, pc, digit, ends, ptr, regs, mem⟩ := leaf_start m e.pc e.leaf
  have first : AtChain m u (12*g+j) (digits g) 0 := by
    refine ⟨pc, ⟨?_,?_,?_,?_,?_⟩, ?_, ends, digit, ptr⟩
    · exact (regs _ (by cases m <;> decide)).trans e.ports.mode
    · exact (regs _ (by cases m <;> decide)).trans e.ports.input
    · exact (regs _ (by cases m <;> decide)).trans e.ports.len
    · exact (regs _ (by cases m <;> decide)).trans e.ports.output
    · exact (regs _ (by cases m <;> decide)).trans e.ports.radix
    · exact (regs _ (by cases m <;> decide)).trans e.top
  obtain ⟨v, loops, path, exit⟩ := all_chains first hf (digit_range g).1 (digit_range g).2 h
  have kept : RegsPreserved (.x28 :: loopRegs) s v :=
    regs.trans path.regs (by cases m <;> decide) (by decide)
  obtain ⟨t, finish, out⟩ := dispatch (m := m) exit.pc exit.ends hj
    ((kept _ (by decide)).trans e.dst) ((kept _ (by decide)).trans e.leaf)
    ((kept _ (by decide)).trans e.count) ((kept _ (by decide)).trans e.offset)
  refine ⟨t, join (join (steps seed) loops) (steps finish), e, ?_,
    kept.trans out.regs (by decide) (by decide), ?_, u, v, path, out⟩
  · rw [out.pc, kept .x1 (by decide)]
  · intro p hp
    exact (out.output.frame p (separate hf hp)).trans ((path.frame p hp.1).trans (mem p))

theorem Outcome.ports (q : Outcome m h s t g j) : Ports t :=
  ⟨(q.regs _ (by decide)).trans q.start.ports.mode,
    (q.regs _ (by decide)).trans q.start.ports.input,
    (q.regs _ (by decide)).trans q.start.ports.len,
    (q.regs _ (by decide)).trans q.start.ports.output,
    (q.regs _ (by decide)).trans q.start.ports.radix⟩

theorem Outcome.next_leaf (q : Outcome m h s t g j) (more : j+1 < LeafMark.size g) :
    Entry m t g (j+1) := by
  obtain ⟨_,_,_,out⟩ := q.trace
  exact ⟨q.pc.trans (if_pos more), q.ports, (q.regs _ (by decide)).trans q.start.top, out.dst,
    out.leaf, (q.regs _ (by decide)).trans q.start.count, out.withinGroup⟩

theorem Outcome.next_group (q : Outcome m h s t g j) (last : j+1 = LeafMark.size g) (more : g < 34) :
    t.pc = m.group ∧ t.getReg .x3 = triples (12*(g+1)) ∧
      t.getReg .x4 = BitVec.ofNat 64 (12*(g+1)) := by
  obtain ⟨_,_,_,out⟩ := q.trace
  have eq : 12*(g+1) = 12*g+j+1 := by rw [full_size more] at last; omega
  rw [eq, q.pc, nextPC, if_neg (by omega), if_pos more]
  exact ⟨rfl, out.dst, out.leaf⟩

/-- Each exported triple comes from the final registers of one of
chains 19, 20 and 21, without a memory equality premise. -/
theorem Outcome.exported (q : Outcome m h s t g j) (i : Nat) (hi : i < 3) :
    ∃ a b v, Chain m h a b (12*g+j) (digits g) (19+i) v ∧
      t.getMem (triples (12*g+j) + BitVec.ofNat 64 (8*(3*i))) = b.getReg .x13 ∧
      t.getMem (triples (12*g+j) + BitVec.ofNat 64 (8*(3*i+1))) = b.getReg .x14 ∧
      t.getMem (triples (12*g+j) + BitVec.ofNat 64 (8*(3*i+2))) = b.getReg .x15 := by
  obtain ⟨_,_,path,out⟩ := q.trace
  obtain ⟨a,b,v,link,lo,mid,upper⟩ := path.endpoint (19+i) (by omega) (by omega)
  refine ⟨a,b,v,link,?_,?_,?_⟩
  · rw [out.output.words _ (by omega)]
    interval_cases i <;> exact lo
  · rw [out.output.words _ (by omega)]
    interval_cases i <;> exact mid
  · rw [out.output.words _ (by omega)]
    interval_cases i <;> exact upper
end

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
