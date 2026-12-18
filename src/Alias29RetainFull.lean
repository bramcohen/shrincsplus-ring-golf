import Alias29RetainSearch
namespace Alias29.Images.Tree.Retain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp FieldTree
open SparseAt (addr)
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 175000
variable {m : Mode} {sk : SecretKey} {s t u : MachineState} {i : Nat} {xs : List Value}

open OracleComp OracleSpec Sr
abbrev Top := Picked × Book
def cached (sk : SecretKey) : OracleComp HashSpec (Option Top) :=
  walk sk 412 0 [] [] [] >>= fun r =>
    Option.map (fun p => (p,r.2)) <$> searchTop r.1

theorem erase (sk : SecretKey) : Option.map Prod.fst <$> cached sk = root sk := by
  unfold cached root Routines.compute
  rw [map_bind,←forget sk 412 0 [] [] [],map_eq_bind_pure_comp,bind_assoc]
  refine bind_congr fun r => ?_
  simp only [Functor.map_map,Function.comp_apply,pure_bind]
  have eq : (fun a => Option.map Prod.fst (Option.map (fun p : Picked => (p,r.2)) a)) = id := by
    funext x;cases x <;> rfl
  rw [eq,id_map]

def schedule (sk : SecretKey) (step : Top → BitVec 256 → Loop.Body) : Startup.Plan Top where
  root := cached sk
  left p := topWord p.1.pair.1
  right p := topWord p.1.pair.2
  step := step

structure Present (p : Top) (s : MachineState) : Prop where
  tree : Picked.At p.1 s
  valid : Valid p.1.leaves
  cells : Stored 412 s p.2
  sp : s.getReg .x2 = 16736256#64

theorem physical (eng : Engines) (step : Top → BitVec 256 → Loop.Body) (e : Entry .sign sk s) :
    SimRun Sign.image s (cached sk) topFuel (Outcome (schedule sk step) Present .sign s) := by
  obtain ⟨t,st,pc,init⟩ := start e
  have initial : Stored 0 t [] := ⟨rfl,by simp⟩
  have g := loopRun (old:=[]) initial 412 init (by simp [Valid]) rfl pc (by unfold Warm;simp)
  unfold cached
  refine SimRun.splice (SimRun.steps_then st g) (by decide) ?_
  rintro v xs c ⟨b,⟨pv,hv,valid,book,price⟩,_,rfl⟩ hb
  have room : 20+bladeFuel 412 0+(4+searchFuel+13) ≤ topFuel := by decide
  refine (SimRun.map (Option.map fun p => (p,xs.2)) (done (eng .sign) hv (fun y h => (valid y h).1) pv)).conseq (by omega) ?_
  rintro u _ f ⟨o,⟨ret,res,sign,sp,kept,fee⟩,rfl⟩ _
  have count := total price fee
  obtain ⟨m,tr⟩ := sign rfl
  refine ⟨count.budget,ret,?_,fun _ => ⟨m,?_⟩⟩
  · have eq : project (schedule sk step) (Option.map (fun p => (p,xs.2)) o) =
        project (plan sk fun _ _ _ _ => pure .stop) o := by unfold project; rw [Option.map_map];rfl
    rw [eq];exact res
  · intro p hp
    cases o with
    | none => contradiction
    | some q =>
      have qeq : (q,xs.2) = p := Option.some.inj hp
      subst p
      refine ⟨(tr _ rfl).1,?_,book.keep kept le_rfl,sp⟩
      change Valid q.leaves
      rw [(tr _ rfl).2]
      exact valid
#print axioms erase

#print axioms physical
end
end Alias29.Images.Tree.Retain
