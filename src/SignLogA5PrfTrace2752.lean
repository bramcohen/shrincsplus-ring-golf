import SignLogA5GroupTrace2752
import HT3CoeffWalk

/-! From exact PRF simulation to one full group. See SignLogA5LeafCalls2752.md. -/
namespace Alias29.U2752.Signer.HT3Marks.Ordered
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open Alias29.Images.Tree (seed128)
open Uniform2752.Asked (calls calls_bind calls_pure)
open HT3.Launch.Group (CallTrace)
open LeafMark (Mode)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem simCalls {α : Type} {R : Execution → α → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec α}
    (sim : ExecSim R exec ideal) (h : Hash) : calls h exec = calls h ideal := by
  induction sim with
  | pure _ => rfl
  | @query_bind _ q f g _ ih =>
    change q :: calls h (f (h q)) = q :: calls h (g (h q))
    rw [ih (h q)]

theorem exactCalls {α : Type} {im : Image} {s : MachineState}
    {ideal : OracleComp HashSpec α} {cost : ExecCost}
    (run : SimRun im s ideal cost.steps (fun _ _ k => k = cost)) (h : Hash) :
    calls h (Riscv.execute im cost.steps s) = calls h ideal := by
  have cut : ExecSim (fun _ _ _ _ => True) (Riscv.execute im cost.steps s) ideal := by
    have eq : ideal >>= pure = ideal := bind_pure ideal
    rw [← eq]
    apply run cost.steps le_rfl pure
    rintro t a k ⟨rfl,_⟩ _
    rw [Nat.sub_self,Riscv.execute]
    exact .pure trivial
  exact simCalls cut h

variable {s u t : MachineState} {g : Nat} {h : Hash} {sk : SecretKey}

theorem prfTrace (q : LeafAll.Part .sign h (seed128 sk) g s u t) :
    CallTrace .sign h s u (TreeLeaf.groupCost g).steps
      (calls h (coefsM (seed128 sk) 3 0 g)) := by
  have run := TreeLeaf.run_group (LeafAll.prf_at .sign) q.ready q.bound q.key
  have eq := exactCalls (cost := TreeLeaf.groupCost g)
    (run.conseq le_rfl (fun _ _ _ r _ => r.2.2)) h
  have tr := CallTrace.of_run q.prf
  rw [eq] at tr
  rw [coefsM,calls_bind,calls_pure,List.append_nil]
  exact tr

theorem partTrace (q : LeafAll.Part .sign h (seed128 sk) g s u t) :
    CallTrace .sign h s t (LeafAll.partSteps .sign g)
      (calls h (coefsM (seed128 sk) 3 0 g) ++
        leafCalls h (12*g) (LeafMark.size g) (HT3Coeff.coefs h sk g)) :=
  (prfTrace q).trans (afterPrf q)

#print axioms simCalls
#print axioms exactCalls
#print axioms prfTrace
#print axioms partTrace
end Alias29.U2752.Signer.HT3Marks.Ordered
