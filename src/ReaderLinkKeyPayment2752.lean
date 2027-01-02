import ReaderLinkBootList2752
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

theorem no_seed_key (s : MachineState) : noKey (seed s) := by
  unfold noKey seed block
  rw [classify_mk _ (by exact (show (2 : BitVec 64).toNat ≠ 3 by decide))]
  exact ⟨by intro h; cases h,by intro h; cases h,by intro h; cases h⟩

theorem signer_key_payment {pair : Node × Node}
    (top : evalWithAnswerFn h (root scanFull sk) = some pair)
    (plain : (unpackWord q.2 0).toNat ≠ 3) (key : ¬ noKey q)
    (seen : q ∈ queryList h (machinePrograms sub .sign (sk,m))) :
    LastPayment sk m h q := by
  obtain ⟨tree,boot⟩ := (topAgreement sk m h pair top).returned
  obtain ⟨arr,scan,start,_⟩ := boot.arrivedBank top
  refine bank_last plain top boot (2^25) (i := 0) rfl arr scan ?_
  have eq := start.state
  rw [startup,evalWithAnswerFn_bind,evalWithAnswerFn_pure] at eq
  rw [← eq]
  refine throughStopped (fun v => v.pc = 0x1238) CYCLE_LIMIT ?_ (signer_recurs h seen)
  intro mem
  have got : q ∈ calls h (startup sk m) := by
    rw [startup,calls_bind,calls_pure,List.append_nil]
    exact mem

  rw [startup_list m top] at got
  rcases List.mem_append.mp got with first|last
  · exact key (safe_on_list _ h (top_safe sk) q first).1
  · rw [List.mem_singleton.mp last] at key
    exact key (no_seed_key _)

#print axioms no_seed_key
#print axioms signer_key_payment
end QueryFuel
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
