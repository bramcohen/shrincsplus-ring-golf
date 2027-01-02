import SymIrAbbrev2752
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
abbrev initialPart.res : Result :=
  ⟨⟨{ RegFile.init with r13 := (eC 0), r14 := (eC 0), r15 := (eC 0), r19 := (bA (bA (bM (eC 22) (eR .x27)) (eR .x9)) (eC 1)), r29 := (eC 0x5000), r30 := (eR .x8) }, [], []⟩, (eC 0x1024), .fuel, 9, 12⟩
theorem initialPart : (symRun {} initialCode 0x1000 9) = some initialPart.res := by rfl
abbrev packetPart.res : Result :=
  let e0 := (.bin .sltu (eR .x9) (eC 1))
  ⟨⟨{ RegFile.init with r20 := e0, r23 := (bS (eC 42) e0), r29 := (eC 0), r30 := (bO (bO (bL (eR .x4) (eC 16)) (eC 0x3000)) (bL (eR .x9) (eC 28))) }, [((mA .x10 56), (eC 0)), ((mA .x10 48), (eC 0)), ((mA .x10 40), (eC 0)), ((mA .x10 32), (eC 0))], [.valid (mA .x10 56) 8, .valid (mA .x10 48) 8, .valid (mA .x10 40) 8, .valid (mA .x10 32) 8]⟩, (eC 0x1034), .fuel, 13, 13⟩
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
