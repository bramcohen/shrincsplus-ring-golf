import ReaderLinkFailedTop2752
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
variable {h : Hash}


open _root_.Alias29.U2752.MaskClasses (row2752)
open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived dispatch_banked)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid ScanB TopBank FailedAt)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open _root_.Alias29.U2752.Top (root scanFull)
open _root_.Alias29.U2752.LogCap.BootProof (topAgreement)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Contest.SaltWire (index stream block)
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word)
attribute [local irreducible] _root_.Alias29.Contest.SaltWire.index


open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout.Exposure
  (noKey top_safe safe_on_list)
open _root_.Alias29.U2752.PacketClassifier (classify_mk)
open _root_.Alias29.Contest.SaltWire (seed)
open _root_.Alias29.U2752.LogCap.BootProof (startup_list)


open _root_.Alias29.U2752.LogCap.BootProof (failed_top_path enter_quiet)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (signer_no_key)

theorem signer_safe (seen : q ∈ queryList h (machinePrograms sub .sign (sk,m))) :
    noKey q := by
  cases eq : evalWithAnswerFn h (root scanFull sk) with
  | some p => exact signer_no_key eq seen
  | none =>
    by_contra key
    obtain ⟨t,n,pre,trace,pc,zero⟩ := failed_top_path m eq
    obtain ⟨start,empty⟩ := (enter_quiet sk m).sound h
    have first := throughTrace start empty (q := q) (by simp) (signer_recurs h seen)
    have later := throughTrace pre trace (fun mem => key (safe_on_list _ h (top_safe sk) q mem).1) first
    have code : CodeAt im 0x1000 (Signer.Entry.callCode ++ [0x00051463,0x3580006f]) :=
      CodeAt.of_take (by decide) (by decide) (by decide) rfl
    have op : fetch im t = some (.base (.BNE .x10 .x0 8)) :=
      (CodeAt.fetch_at code 4 _ rfl t pc).trans rfl
    let u := t.setPC 0x1014
    have step : ordinaryStep t (.base (.BNE .x10 .x0 8)) = some u := by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true,zero,
        show t.getReg .x0 = 0 from rfl,pc] <;> rfl
    have jump : fetch im u = some (.base (.JAL .x0 0x358)) :=
      (CodeAt.fetch_at code 5 _ rfl u rfl).trans rfl
    have run : Steps im t 2 2 (u.setPC 0x136c) := .step op step (.step jump rfl (.refl _))
    exact no_reject rfl (throughSteps run later)

#print axioms signer_safe
end QueryFuel
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
