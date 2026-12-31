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

abbrev mulPart.res : Result := eval% ((symRun {} (maddCode.take 16) 0x1000 16).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem mulPart : (symRun {} (maddCode.take 16) 0x1000 16) = some mulPart.res := Eq.refl (some mulPart.res)
#print axioms mulPart
abbrev splitPart.res : Result := eval% ((symRun {} ((maddCode.drop 16).take 18) 0x1000 18).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem splitPart : (symRun {} ((maddCode.drop 16).take 18) 0x1000 18) = some splitPart.res := Eq.refl (some splitPart.res)
#print axioms splitPart
abbrev fixPart.res : Result := eval% ((symRun {} ((maddCode.drop 34).take 5) 0x1000 5).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem fixPart : (symRun {} ((maddCode.drop 34).take 5) 0x1000 5) = some fixPart.res := Eq.refl (some fixPart.res)
#print axioms fixPart
abbrev packPart.res : Result := eval% ((symRun {} ((maddCode.drop 40).take 5) 0x1000 5).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem packPart : (symRun {} ((maddCode.drop 40).take 5) 0x1000 5) = some packPart.res := Eq.refl (some packPart.res)
#print axioms packPart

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
