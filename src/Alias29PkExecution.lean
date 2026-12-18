import Alias29PkTail
import Alias29SignPhysical
namespace Alias29.Images.Pk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup ShrincsGolfCandidate.S2795.Scheme
noncomputable section
set_option maxRecDepth 3600
set_option maxHeartbeats 130000

abbrev Top := Option (Node × Node)
def kgPlan (tree : OracleComp HashSpec Top) := tree >>= fun top => root (top.getD (0,0))
structure Invocation (s t : MachineState) : Prop where
  pc : t.pc = Keygen.PC_CODE_ht_tree
  ret : t.getReg .x1 = PK 8
  sp : t.getReg .x2 = 16776448#64
  layer : t.getReg .x10 = 3
  index : t.getReg .x11 = 0
  heap : t.getReg .x12 = 327680
  left : t.getReg .x13 = -1
  right : t.getReg .x14 = -1
  metaPtr : t.getReg .x15 = 16776448#64
  profile : t.getReg .x16 = 16776576#64
  mem : t.mem = s.mem

variable {tree : OracleComp HashSpec Top} {sk : SecretKey}

theorem entry (sk : SecretKey) : ∃ t, Steps Keygen.image (initialState candidate .keygen sk) 8 8 t ∧
    Invocation (initialState candidate .keygen sk) t := by
  have sp : (initialState candidate .keygen sk).getReg .x2 = 16776448#64 := by
    have db : dataBase (candidate.image .keygen) = 16776448 := Keygen.facts.2
    unfold initialState
    simp only [db]
    rfl
  have st := blk k0 (by decide) _ (pcInitial candidate .keygen sk) trivial
  exact ⟨_,st,rfl,rfl,sp,rfl,rfl,rfl,rfl,rfl,sp,(congrArg (· + 128#64) sp).trans (by decide),rfl⟩

def Required (tree : OracleComp HashSpec Top) (sk : SecretKey) :=
    ∀ t, Invocation (initialState candidate .keygen sk) t →
    SimRun Keygen.image t tree topFuel (fun u top c =>
      topBudget c ∧ u.pc = PK 8 ∧ KgResult u top)
def kgFuel := 8+topFuel+129
theorem kgRun (h : Required tree sk) :
    SimRun Keygen.image (initialState candidate .keygen sk) (kgPlan tree) kgFuel
      (fun u pk c => finalAt u pk ∧ c.blocks ≤ 491162 ∧ c.calls ≤ c.blocks ∧
        3 ≤ c.calls ∧ c.cycles+1 ≤ 130*c.blocks+104547687) := by
  obtain ⟨t,st,call⟩ := entry sk
  unfold kgPlan
  refine SimRun.splice (SimRun.steps_then st (h t call)) (by unfold kgFuel;omega) ?_
  rintro u top c ⟨d,⟨b,pc,res⟩,_,rfl⟩ hc
  refine (tail pc res).conseq (by unfold kgFuel;omega) ?_
  rintro z pk f ⟨fin,fee⟩ _
  refine ⟨fin,?_⟩
  unfold Cost at fee
  unfold topBudget at b
  simp only [ExecCost.add]
  omega

def same (e : Execution) (pk : PublicKey) (b q : Nat) :=
    e.exit = .success ∧ readBuffer e.state 32 16 = pk ∧ e.compressions = b ∧ b ≤ 491162 ∧
    q ≤ b ∧ 3 ≤ q ∧ e.cycles ≤ 130*b+104547687 ∧ e.cycles ≤ Cycles.keygen

theorem kgExecute (h : Required tree sk) :
    ExecSim same (Riscv.execute Keygen.image CYCLE_LIMIT (initialState candidate .keygen sk)) (kgPlan tree) := by
  refine (kgRun h).halt (by decide) ?_
  rintro t pk c ⟨⟨f,k,b,out⟩,hb,hq,h3,hc⟩ _
  refine ⟨f,k,?_,out,rfl,hb,hq,h3,hc,?_⟩
  · simp only [b]
    rfl
  · rw [show Cycles.keygen = 168409888 by decide +kernel]
    dsimp only
    omega

#print axioms kgExecute
end
end Alias29.Images.Pk
