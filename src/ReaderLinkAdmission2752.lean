import ReaderLinkFuel2752
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.Reader.Program (queryList queryList_bind queryList_pure)
open _root_.Alias29.U2752.KeygenPath (selfRunUntil selfRunUntil_sim)
open VerifierRelease (sim_calls PrefixCalls steps_calls hash_calls halt_calls calls_stable map_calls)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
variable {img : Image} {q : Query} {s t u : MachineState}
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog (sub)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (Started startup common)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open _root_.Alias29.U2752.SignerLog.History (im)
open _root_.Alias29.U2752.LogCap (tailEntry ScanAt)
open _root_.Alias29.Contest (machinePrograms)
open Uniform2752.Reader.PM
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Asked (calls calls_bind calls_pure)
variable {sk : SecretKey} {m : Message} {p : P} {zeros : Zeros p}


namespace QueryFuel
open Uniform2752.Reader.Program (queryList_cons)
variable (h : Hash)

def Admitted (sk : SecretKey) (m : Message) (s : MachineState) (K : ℕ) :=
  ∀ q, q ∈ queryList h (Riscv.execute im K s) →
    q ∈ queryList h (machinePrograms sub .sign (sk,m))

theorem initial (sk : SecretKey) (m : Message) :
    Admitted h sk m (tailEntry sk m) CYCLE_LIMIT := by
  intro q mem
  unfold machinePrograms
  rw [map_calls]
  simp only [Submission.run,queryList_bind,queryList_pure,List.append_nil]
  exact mem

theorem onward {cut : MachineState → Prop} {K n k : ℕ}
    (adm : Admitted h sk m s K) (pre : Prefix im h cut s t n) (room : n + k ≤ K) :
    Admitted h sk m t k := by
  intro q mem
  apply adm q
  have eq := pre 0
  rw [Nat.zero_add] at eq
  have state : (evalWithAnswerFn h (selfRunUntil im cut n s)).1 = t :=
    congrArg Prod.fst eq
  have steps : (evalWithAnswerFn h (selfRunUntil im cut n s)).2.steps = n :=
    congrArg Prod.snd eq
  rw [stoppedQueries im h cut s n K (by omega),List.mem_append]
  right
  rw [state,steps,show K - n = k + (K - n - k) by omega]
  exact more_fuel h k _ t mem

theorem traced {cut : MachineState → Prop} {K : ℕ} {qs : List Query}
    (adm : Admitted h sk m s K) (tr : TracePrefix h cut s t K qs)
    (mem : q ∈ qs) :
    q ∈ queryList h (machinePrograms sub .sign (sk,m)) := by
  apply adm q
  rw [stoppedQueries im h cut s K K le_rfl,List.mem_append]
  left
  have eq := tr 0
  rw [Nat.zero_add] at eq
  change q ∈ calls h (selfRunUntil SignerLog.image cut K s)
  rw [eq]
  exact List.mem_append_left _ mem

#print axioms initial
#print axioms onward
#print axioms traced
end QueryFuel
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
