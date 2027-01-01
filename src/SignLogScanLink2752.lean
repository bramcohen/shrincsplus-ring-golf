import SignLogExitLink2752
import SignLogSkipRun2752
import SignImagePlan2752
import SignLogToHT22752

/-! Interpreter fuel through the two skips and the selected route. -/
namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Contest
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place pick)
open Alias29.U2752.Signer.Scan (Invariant Records Paying)
open Uniform2752.GiveUp.Phys (selectPhys selectPhys_some)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index

variable {entry s : MachineState} {h : Hash} {mark : Mark} {inv : Invariant}
  {n k : ℕ} {st : St} {p : Place}

local notation "answer" => h (SaltWire.index entry h (2^25 - (n+1)))

theorem skip_link (l : Live' entry h mark inv (n+1) (k+1) st s) (record : Records inv)
    (miss : selectPhys mark st.1 answer = none) (more : 0 < n) :
    ∃ t st', ExitLink image h s t 396 ∧ Live' entry h mark inv n (k+1) st' t ∧ st'.1 = st.1 := by
  obtain ⟨t,j,c,run⟩ := skip_run l (fun _ _ => record) miss
  have ht := Signer.Plan.ticks_le answer
  obtain ⟨le,bound⟩ := run.bounded
  refine ⟨t,_,?_,run.again l.2 more,rfl⟩
  refine ⟨72 + DigestGate.ticks answer + j,by omega,fun fuel => ?_⟩
  have exitEq := congrArg Execution.exit (run.run fuel)
  exact exitEq

theorem pay_link (l : Live' entry h mark inv (n+1) (k+1) st s) (record : Records inv)
    (hit : selectPhys mark st.1 answer = some p) :
    ∃ u, ExitLink image h s u 389 ∧ Paying s u (2^25 - (n+1)) answer p := by
  have picked := (selectPhys_some hit).1
  obtain ⟨t,route,pc,f,mem⟩ := Signer.Scan.Log.route l.1.ready l.1.target answer
  have loc : t.pc = 0x1360 := by rw [pc,DigestGate.nextPC,picked]; rfl
  obtain ⟨j,c,u,run,le,cap,out⟩ :=
    live_history' l.1 record l.2 picked (t := t.setPC 0x1378) rfl (f.setPC _) mem
  rcases out with ⟨miss,_⟩ | ⟨_,pay⟩
  · rw [Phys.select'_eq,hit] at miss
    cases miss
  refine ⟨u,?_,pay⟩
  obtain ⟨prep,op,_,_⟩ := Signer.Scan.Log.call l.1.ready
  have hash := ExitLink.hash (h := h) op.op op.mode op.valid
  rw [op.input] at hash
  have suffix := route.trans ((jump' loc).trans run)
  have ht := Signer.Plan.ticks_le answer
  exact (((ExitLink.steps prep).trans hash).trans (ExitLink.steps suffix)).weaken (by omega)

#print axioms skip_link
#print axioms pay_link
end Alias29.U2752.SignerLog.Scan
