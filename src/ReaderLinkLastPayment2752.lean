import ReaderLinkFuel2752
import Uniform2752NonceReadInstalled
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

theorem no_reject (pc : s.pc = 0x136c) (read : recurs im h q s) : False := by
  let u := execInstrBr s (.ADDI .x5 .x0 1)
  have first : fetch im s = some (.base (.ADDI .x5 .x0 1)) :=
    (CodeAt.fetch_at SignerLog.Scan.exit_at' 3 _ rfl s pc).trans rfl
  have up : u.pc = 0x1370 := congrArg (· + 4) pc
  have second : fetch im u = some (.base (.ADDI .x10 .x0 1)) :=
    (CodeAt.fetch_at SignerLog.Scan.exit_at' 4 _ rfl u up).trans rfl
  have endpc : (Signer.Scan.halt s).pc = 0x1374 := congrArg (· + 4) up
  have last : fetch im (Signer.Scan.halt s) = some (.base .ECALL) :=
    (CodeAt.fetch_at SignerLog.Scan.exit_at' 5 _ rfl _ endpc).trans rfl
  have run : Steps im s 2 2 (Signer.Scan.halt s) := .step first rfl (.step second rfl (.refl _))
  obtain ⟨n,_,mem⟩ := throughSteps run read 0
  rw [halt_calls h last rfl n] at mem
  cases mem

theorem cut_live {ready : LogCap.Index} {i j : ℕ}
    (cut : LogCap.Cut ready i j s) (read : recurs im h q s) : ready i j s :=
  cut.resolve_right (fun bad => no_reject bad.2 read)

def LastPayment (sk : SecretKey) (m : Message) (h : Hash) (q : Query) :=
  ∃ x : Paid, x.sk = sk ∧ x.m = m ∧ x.h = h ∧ TopBank x.old ∧
    Arrived x.entry x.h x.t ∧ recurs im x.h q x.t ∧
    ¬ ∃ r t, FailedAt x r t ∧ recurs im x.h q t

theorem bank_last {pair : Node × Node} {tree : MachineState}
    (plain : (unpackWord q.2 0).toNat ≠ 3)
    (top : evalWithAnswerFn h (root scanFull sk) = some pair)
    (boot : LogCap.BootProof.Returned sk m h pair tree)
    (fuel : ℕ) {i j : ℕ} {fs : Uniform2752.Loop.History P} {s : MachineState}
    (bound : i + fuel = 2^25) (arr : Arrived (tailEntry sk m) h s)
    (scan : ScanB (tailEntry sk m) tree h (mark pair) fs i j s)
    (read : recurs im h q s) : LastPayment sk m h q := by
  induction fuel generalizing i j fs s with
  | zero =>
    have live := scan.1.live.2
    omega
  | succ n ih =>
    obtain ⟨_,_,u,step,_,route⟩ := dispatch_banked scan
    have here := arr.scan scan.1 step
    have call := LogCap.call scan.1
    have ne : q ≠ index (tailEntry sk m) h i := by
      intro eq
      apply plain
      rw [eq]
      unfold index
      simp only [stream,block,query_word 1 (by decide) _ (show 0 < 8 * 1 by decide)]
      rfl
    have later := throughSteps step (throughHash call.atHash ne (throughSteps call.prep read))
    rcases route with ⟨_,stop⟩ | ⟨r,sel,pay⟩
    · exact ih (i := i+1) (by omega) here (cut_live stop later) later
    obtain ⟨_,_,start,front⟩ := boot.arrivedBank top
    let x : Paid := ⟨sk,m,h,pair,tree,fs,i,j,s,u,r,top,boot,front,start,scan.1,sel,pay⟩
    by_cases fail : ∃ row t, FailedAt x row t ∧ recurs im x.h q t
    · obtain ⟨row,t,⟨path,back,zero,bank,_⟩,late⟩ := fail
      obtain ⟨e,again,stop,last⟩ := back.zeroRead LogCap.installed bank zero late
      have atE := (here.trans path).trans again
      exact ih (i := i+1) (by omega) atE (cut_live stop last) last
    exact ⟨x,rfl,rfl,rfl,scan.2,here,later,fail⟩

theorem signer_last {pair : Node × Node}
    (top : evalWithAnswerFn h (root scanFull sk) = some pair)
    (plain : (unpackWord q.2 0).toNat ≠ 3) (row : row2752 q ≠ none)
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
  exact row (start.commonCalls q got).2

#print axioms no_reject
#print axioms cut_live
#print axioms bank_last
#print axioms signer_last
end QueryFuel
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
