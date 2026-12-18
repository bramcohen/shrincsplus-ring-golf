import Alias29TreeSearch
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
noncomputable section
set_option maxHeartbeats 125000
set_option maxRecDepth 3600

variable {A : Type} {d : Plan A} {m : Mode} {sk : SecretKey} {s : MachineState}
  {ctx : A → MachineState → Prop} {r : Routines} {find : List Value → OracleComp HashSpec (Option A)}

def Routines.compute (r : Routines) (f : List Value → OracleComp HashSpec (Option A)) :=
  r.loop 412 0 [] [] >>= f

def Tight (c : ExecCost) := Cash c 483743 104116601
theorem total {b c : ExecCost} (x : paid 412 0 b) (y : Cash c 101364 66095295) :
    Tight (((ExecCost.mk 20 20 0 0).add b).add c) := by
  unfold paid groups at x
  unfold Tight
  unfold Cash at *
  simp only [ExecCost.add]
  omega
theorem Tight.budget {c : ExecCost} (h : Tight c) : topBudget c := by
  unfold Tight Cash at h
  unfold topBudget
  omega

theorem full (p : Parts r m sk) (sub : Search d ctx m find) (e : Entry m sk s) :
    SimRun m.image s (r.compute find) topFuel (fun u x c => Tight c ∧ Outcome d ctx m s u x c) := by
  obtain ⟨t,st,pc,init⟩ := start e
  have g := loopRun (old:=[]) p 412 init (by simp [AllLegal]) rfl pc (by unfold Warm;simp)
  unfold Routines.compute
  refine SimRun.splice (SimRun.steps_then st g) (by decide) ?_
  rintro v xs c ⟨b,⟨pv,hv,valid,price⟩,_,rfl⟩ hb
  have room : 20+bladeFuel 412 0+(4+searchFuel+13) ≤ topFuel := by decide
  refine (searchRun sub hv valid pv).conseq (by omega) ?_
  rintro u o f ⟨ret,res,sign,fee⟩ _
  have count := total price fee
  exact ⟨count,count.budget,ret,res,sign⟩

theorem shared (p : ∀ m, Parts r m sk) (sub : ∀ m, Search d ctx m find)
    (eq : d.root = r.compute find) : Shared d ctx sk := by
  intro m t entry
  rw [eq]
  exact (full (p m) (sub m) entry).conseq le_rfl fun _ _ _ h _ => h.2

#print axioms shared
end
end Alias29.Images.Tree
