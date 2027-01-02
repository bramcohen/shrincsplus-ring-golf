import LeafHorner2752

/-! Entry, Horner loop and packet setup at every HT3 chain start. -/

namespace Alias29.U2752.LeafPoly
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000

def chainRegs : List Reg := [.x19,.x23,.x29] ++ polyRegs
def evalPoint (s : MachineState) := 22 * s.getReg .x27 + s.getReg .x9 + 1
def header (s : MachineState) :=
  ((s.getReg .x4 <<< 16) ||| 0x3000) ||| (s.getReg .x9 <<< 28)
def lastStep (c : Word) : Word := 42 - (if c.ult 1 then 1 else 0)
def OutsidePacket (a : Word) := a.toNat < 0x2020 ∨ 0x2040 ≤ a.toNat

structure ChainExit (s t : MachineState) (sign : Bool) (n : Nat) : Prop where
  pc : t.pc = mark sign
  regs : RegsPreserved chainRegs s t
  frame : ∀ a, OutsidePacket a → t.getMem a = s.getMem a
  pad : ∀ a ∈ [0x2020,0x2028,0x2030,0x2038], t.getMem a = 0
  step : t.getReg .x29 = 0
  last : t.getReg .x23 = lastStep (s.getReg .x9)
  hdr : t.getReg .x30 = header s
  value : acc t = horner (words s) (evalPoint s) (s.getReg .x26) n (0,0,0)

private def initialCode := (chainCode false).take 9
private def packetCode := ((chainCode false).drop 15).take 13
abbrev initialPart.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r13 := (.c 0#64), r14 := (.c 0#64), r15 := (.c 0#64), r19 := (.bin .add (.bin .add (.bin .mul (.c 22#64) (.reg .x27)) (.reg .x9)) (.c 1#64)), r29 := (.c 0x5000#64), r30 := (.reg .x8) }, [], []⟩, (.c 0x1024#64), .fuel, 9, 12⟩
theorem initialPart : (symRun {} initialCode 0x1000 9) = some initialPart.res := by rfl
abbrev packetPart.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sltu (.reg .x9) (.c 1#64))
  ⟨⟨{ RegFile.init with r20 := e0, r23 := (.bin .sub (.c 42#64) e0), r29 := (.c 0#64), r30 := (.bin .or (.bin .or (.bin .sll (.reg .x4) (.c 16#64)) (.c 0x3000#64)) (.bin .sll (.reg .x9) (.c 28#64))) }, [(⟨(some (.reg .x10)), 56#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 48#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 40#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 32#64⟩, (.c 0#64))], [.valid ⟨(some (.reg .x10)), 56#64⟩ 8, .valid ⟨(some (.reg .x10)), 48#64⟩ 8, .valid ⟨(some (.reg .x10)), 40#64⟩ 8, .valid ⟨(some (.reg .x10)), 32#64⟩ 8]⟩, (.c 0x1034#64), .fuel, 13, 13⟩
theorem packetPart : (symRun {} packetCode 0x1000 13) = some packetPart.res := by rfl

variable {sign : Bool} {s t : MachineState} {n : Nat}

private theorem prepare (pc : s.pc = chain sign) (top : s.getReg .x8 = coeff n) :
    ∃ t, Steps (image sign) s 9 12 t ∧ t.pc = polyPC sign ∧ RegsPreserved chainRegs s t ∧
      t.mem = s.mem ∧ t.getReg .x30 = coeff n ∧ t.getReg .x29 = 0x5000 ∧
      t.getReg .x19 = evalPoint s ∧ acc t = (0,0,0) := by
  have code : CodeAt (image sign) (chain sign + 0) initialCode :=
    CodeAt.sub (chain_at sign) 0 9 (by cases sign <;> decide)
  have r := symRun_reloc initialPart rfl code s (by rw [pc, add_zero]) True.intro
  exact ⟨_,r,bv_reloc_off _ 0 0x1024 36 (by decide),SymState.regsPreserved rfl _ _,
    rfl,top,rfl,rfl,rfl⟩

private theorem packet (pc : s.pc = chain sign + 60) (src : s.getReg .x10 = 0x2000) :
    ∃ t, Steps (image sign) s 13 13 t ∧ t.pc = mark sign ∧
      RegsPreserved chainRegs s t ∧ (∀ a, OutsidePacket a → t.getMem a = s.getMem a) ∧
      (∀ a ∈ [0x2020,0x2028,0x2030,0x2038], t.getMem a = 0) ∧
      t.getReg .x29 = 0 ∧ t.getReg .x23 = lastStep (s.getReg .x9) ∧
      t.getReg .x30 = header s ∧ acc t = acc s := by
  have code : CodeAt (image sign) (chain sign + 60) packetCode :=
    CodeAt.sub (chain_at sign) 15 13 (by cases sign <;> decide)
  have r := symRun_reloc packetPart rfl code s pc (by
    simp only [Result.obligs,packetPart.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,src]
    decide)
  refine ⟨_,r,(bv_reloc_off _ 60 0x1034 112 (by decide)).trans (by cases sign <;> rfl),
    SymState.regsPreserved rfl _ _,?_,?_,rfl,rfl,rfl,rfl⟩
  · intro a ha
    unfold OutsidePacket at ha
    apply memEval_frame
    simp only [packetPart.res, List.mem_cons,List.not_mem_nil, or_false]
    rintro x (rfl|rfl|rfl|rfl) <;> simp only [Addr.eval,E.eval,src] <;>
      rintro rfl <;> exact absurd ha (by decide)
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl <;>
      simp only [SymState.toState_getMem,packetPart.res,memEval,Addr.eval,E.eval,src] <;> rfl

/-- The same chain routine is used at the first chain and after every
non-final endpoint. Only the four padding words can change. -/
theorem chain_run (pc : s.pc = chain sign) (pos : 0 < n) (bound : n ≤ 25)
    (top : s.getReg .x8 = coeff n) (src : s.getReg .x10 = 0x2000) :
    ∃ t, Steps (image sign) s (22+46*n) (25+67*n) t ∧ ChainExit s t sign n := by
  obtain ⟨u,r,upc,ur,um,ui,beg,x,init⟩ := prepare pc top
  obtain ⟨v,q,vpc,vr,vm,val⟩ := poly_run (sign := sign) (s := u) n bound
    (by rw [if_neg (by omega : n ≠ 0)]; exact upc) ui beg
  have sv : RegsPreserved chainRegs s v := ur.trans vr (fun _ h => h) (by decide)
  obtain ⟨t,y,tpc,tr,tm,pad,step,last,hdr,ta⟩ := packet vpc ((sv _ (by decide)).trans src)
  refine ⟨t, ((r.trans q).trans y).of_eq (by omega) (by omega), tpc,
    fun a h => (tr a h).trans (sv a h), ?_, pad, step, ?_, ?_, ?_⟩
  · intro a ha
    exact (tm a ha).trans (congrFun (vm.trans um) a)
  · rw [last, sv .x9 (by decide)]
  · rw [hdr, header, sv .x4 (by decide), sv .x9 (by decide)]
    rfl
  · have eq : words u = words s := by unfold words MachineState.getMem; rw [um]
    rw [ta,val,init,x,eq,ur .x26 (by decide)]

#print axioms chain_run
end Alias29.U2752.LeafPoly
