import LeafPlacement2752

/-! Word-level operation of the two HT3 multiply-add sites, including
both equal-cost correction paths and the return through x31. -/

namespace Alias29.U2752.LeafPoly
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000

abbrev Triple := Word × Word × Word
def acc (s : MachineState) : Triple := (s.getReg .x13, s.getReg .x14, s.getReg .x15)
def addend (s : MachineState) : Triple := (s.getReg .x16, s.getReg .x17, s.getReg .x18)

private def carry (sum rhs : Word) : Word := if sum.ult rhs then 1 else 0

/-- Low three limbs of the product and addend as computed by the RV64 registers. -/
def product (a : Triple) (x : Word) (b : Triple) : Triple :=
  let lo := a.1 * x + b.1
  let up := rv64_mulhu a.1 x + carry lo b.1
  let mid := a.2.1 * x + b.2.1
  let hi := a.2.2 * x + rv64_mulhu a.2.1 x + b.2.2 + carry mid b.2.1
  (lo, mid + up, hi + carry (mid + up) up)

/-- The test for a quotient increment compares the high part after
adding 33. Each output is the quotient word and the three result limbs. -/
def reduce (a : Triple) (d : Word) : Word × Triple :=
  let upper := (a.2.2 <<< 7) ||| (a.2.1 >>> 57)
  let q := rv64_divu upper d
  let r := rv64_remu upper d
  let delta := (q <<< 5) + q
  let lo := a.1 + delta
  let mid := (a.2.1 <<< 7 >>> 7) + carry lo delta
  let next := lo + 33
  let extra := mid + carry next lo
  if ((extra >>> 57) + r).ult d then
    (q, lo, mid + (r <<< 57), (r + (mid >>> 57)) >>> 7)
  else (q + 1, next, extra <<< 7 >>> 7, 0)

def madd (a : Triple) (x : Word) (b : Triple) (d : Word) := reduce (product a x b) d
def maddRegs : List Reg := [.x13,.x14,.x15,.x20,.x21,.x22,.x25]

abbrev mulPart.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .mul (.reg .x13) (.reg .x19))
  let e1 : E := (.bin .add e0 (.reg .x16))
  let e2 : E := (.bin .mul (.reg .x14) (.reg .x19))
  let e3 : E := (.bin .add e2 (.reg .x17))
  let e4 : E := (.bin .mulhu (.reg .x13) (.reg .x19))
  let e5 : E := (.bin .sltu e1 (.reg .x16))
  let e6 : E := (.bin .add e4 e5)
  let e7 : E := (.bin .add e3 e6)
  let e8 : E := (.bin .sltu e7 e6)
  ⟨⟨{ RegFile.init with r13 := e1, r14 := e7, r15 := (.bin .add (.bin .add (.bin .add (.bin .add (.bin .mul (.reg .x15) (.reg .x19)) (.bin .mulhu (.reg .x14) (.reg .x19))) (.reg .x18)) (.bin .sltu e3 (.reg .x17))) e8), r20 := e6, r21 := e8 }, [], []⟩, (.c 0x1040#64), .fuel, 16, 31⟩
theorem mulPart : (symRun {} (maddCode.take 16) 0x1000 16) = some mulPart.res := by rfl
abbrev splitPart.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x15) (.c 7#64))
  let e1 : E := (.bin .srl (.reg .x14) (.c 57#64))
  let e2 : E := (.bin .or e0 e1)
  let e3 : E := (.bin .divu e2 (.reg .x26))
  let e4 : E := (.bin .sll e3 (.c 5#64))
  let e5 : E := (.bin .add e4 e3)
  let e6 : E := (.bin .add (.reg .x13) e5)
  let e7 : E := (.bin .sll (.reg .x14) (.c 7#64))
  let e8 : E := (.bin .srl e7 (.c 7#64))
  let e9 : E := (.bin .sltu e6 e5)
  let e10 : E := (.bin .add e8 e9)
  let e11 : E := (.bin .remu e2 (.reg .x26))
  let e12 : E := (.bin .add e6 (.c 33#64))
  let e13 : E := (.bin .sltu e12 e6)
  let e14 : E := (.bin .add e10 e13)
  let e15 : E := (.bin .srl e14 (.c 57#64))
  let e16 : E := (.bin .add e15 e11)
  ⟨⟨{ RegFile.init with r13 := e6, r14 := e10, r15 := e11, r20 := e12, r21 := e14, r22 := e16, r25 := e3 }, [], []⟩, (.ite .ltu e16 (.reg .x26) (.c 0x1060#64) (.c 0x1048#64)), .branch, 18, 24⟩
theorem splitPart : (symRun {} ((maddCode.drop 16).take 18) 0x1000 18) = some splitPart.res := by rfl
abbrev fixPart.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r13 := (.reg .x20), r14 := (.bin .srl (.bin .sll (.reg .x21) (.c 7#64)) (.c 7#64)), r15 := (.c 0#64), r25 := (.bin .add (.reg .x25) (.c 1#64)) }, [], []⟩, (.c 0x1014#64), .fuel, 5, 5⟩
theorem fixPart : (symRun {} ((maddCode.drop 34).take 5) 0x1000 5) = some fixPart.res := by rfl
abbrev packPart.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x15) (.c 57#64))
  let e1 : E := (.bin .srl (.reg .x14) (.c 57#64))
  ⟨⟨{ RegFile.init with r14 := (.bin .add (.reg .x14) e0), r15 := (.bin .srl (.bin .add (.reg .x15) e1) (.c 7#64)), r20 := e0, r21 := e1 }, [], []⟩, (.c 0x1014#64), .fuel, 5, 5⟩
theorem packPart : (symRun {} ((maddCode.drop 40).take 5) 0x1000 5) = some packPart.res := by rfl

variable {sign : Bool} {site : Site} {s : MachineState}

namespace Site

private theorem back {i : Nat} (w : maddCode[i]? = some 0x000f8067)
    (pc : s.pc = maddPC site + BitVec.ofNat 64 (4*i)) :
    Steps (image site) s 1 1 (s.setPC (s.getReg .x31 &&& ~~~1#64)) := by
  have f : fetch (image site) s = some (.base (.JALR .x0 .x31 0)) :=
    (CodeAt.fetch_at (madd_at site) i _ w s pc).trans rfl
  refine .step f ?_ (.refl _)
  simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
    MachineState.setReg, signExtend12]

private theorem split_run (pc : s.pc = maddPC site + 64) :
    ∃ t, Steps (image site) s 24 30 t ∧ t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      RegsPreserved maddRegs s t ∧ t.mem = s.mem ∧
      (t.getReg .x25, acc t) = reduce (acc s) (s.getReg .x26) := by
  have r := symRun_reloc splitPart rfl (CodeAt.sub (madd_at site) 16 18 (by decide)) s pc True.intro
  set u := splitPart.res.st.toState s _ with hu
  have regs : RegsPreserved maddRegs s u := SymState.regsPreserved rfl _ _
  have branch : u.pc = (if (u.getReg .x22).ult (s.getReg .x26) then 0x1060#64 else 0x1048#64) +
      (maddPC site + 64 - 0x1000#64) := rfl
  by_cases h : (u.getReg .x22).ult (s.getReg .x26) = true
  · have upc : u.pc = maddPC site + 160 := by
      rw [branch, if_pos h]
      exact bv_reloc_off _ _ _ _ rfl
    have q := symRun_reloc packPart rfl (CodeAt.sub (madd_at site) 40 5 (by decide)) u upc True.intro
    set v := packPart.res.st.toState u _ with hv
    have vpc : v.pc = maddPC site + 180 := bv_reloc_off _ 160 0x1014 180 (by decide)
    have keeps : RegsPreserved maddRegs u v := SymState.regsPreserved rfl _ _
    refine ⟨_, (r.trans q).trans (back (i := 45) rfl vpc), rfl,
      fun x hx => MachineState.getReg_setPC.trans ((keeps x hx).trans (regs x hx)), rfl, ?_⟩
    unfold reduce
    dsimp only
    exact (if_pos h).symm
  · have upc : u.pc = maddPC site + 136 := by
      rw [branch, if_neg h]
      exact bv_reloc_off _ _ _ _ rfl
    have q := symRun_reloc fixPart rfl (CodeAt.sub (madd_at site) 34 5 (by decide)) u upc True.intro
    set v := fixPart.res.st.toState u _ with hv
    have vpc : v.pc = maddPC site + 156 := bv_reloc_off _ 136 0x1014 156 (by decide)
    have keeps : RegsPreserved maddRegs u v := SymState.regsPreserved rfl _ _
    refine ⟨_, (r.trans q).trans (back (i := 39) rfl vpc), rfl,
      fun x hx => MachineState.getReg_setPC.trans ((keeps x hx).trans (regs x hx)), rfl, ?_⟩
    unfold reduce
    dsimp only
    exact (if_neg h).symm

/-- Exact cost on every input, including the correction path. -/
theorem madd_run (pc : s.pc = maddPC site) :
    ∃ t, Steps (image site) s 40 61 t ∧ t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      RegsPreserved maddRegs s t ∧ t.mem = s.mem ∧
      (t.getReg .x25, acc t) = madd (acc s) (s.getReg .x19) (addend s) (s.getReg .x26) := by
  have r := symRun_reloc mulPart rfl (CodeAt.sub (madd_at site) 0 16 (by decide)) s
    (by rw [pc, BitVec.add_zero]) True.intro
  set u := mulPart.res.st.toState s _ with hu
  have upc : u.pc = maddPC site + 64 := bv_reloc_off _ 0 0x1040 64 (by decide)
  have regs : RegsPreserved maddRegs s u := SymState.regsPreserved rfl _ _
  obtain ⟨t,q,ret,keeps,mem,data⟩ := split_run upc
  exact ⟨t, r.trans q, ret, fun x hx => (keeps x hx).trans (regs x hx), mem, data⟩

end Site

theorem madd_run (pc : s.pc = maddPC sign) :
    ∃ t, Steps (image sign) s 40 61 t ∧ t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      RegsPreserved maddRegs s t ∧ t.mem = s.mem ∧
      (t.getReg .x25, acc t) = madd (acc s) (s.getReg .x19) (addend s) (s.getReg .x26) :=
  Site.madd_run (site := .top sign) pc

#print axioms madd_run
end Alias29.U2752.LeafPoly
