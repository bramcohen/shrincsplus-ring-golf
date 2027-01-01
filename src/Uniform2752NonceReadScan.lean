import Uniform2752NonceReadStart

/-! Dispatch does not ask a deleted packet. See NonceRun2752.md. -/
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
variable {img : Image} {h : Hash} {q : Query} {s t u : MachineState}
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
open _root_.Alias29.Contest.SaltWire (index stream block)
open _root_.Alias29.U2752.Signer.Scan (reply)
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel (Atom)
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word)
open Uniform2752.Digest (Mark)
attribute [local irreducible] _root_.Alias29.Contest.SaltWire.index

theorem throughHash {r : Query} (op : Issued.QueryAt im r s) (ne : q ≠ r)
    (read : recurs im h q s) : recurs im h q (writeHash s (h r)) := by
  have link := hash_calls h op.op op.mode op.valid
  rw [op.input] at link
  exact throughCalls link (by simpa using ne) read

theorem throughScan {entry tree : MachineState} {tag : Mark}
    {fs : Uniform2752.Loop.History P} {i j n c : ℕ}
    (scan : ScanAt entry tree h tag fs i j s)
    (run : Steps im (reply s (h (index entry h i))) n c t)
    (cut : CutCell p zeros q) (read : recurs im h q s) :
    recurs im h q t := by
  have call := LogCap.call scan
  have ne : q ≠ index entry h i := by
    obtain ⟨l,rfl⟩ := cut
    intro eq
    let atom := Atom.ring 1 (siteIndex p l.1) 7 l.2 (zeros l.1).1 (zeros l.1).2
    apply (atom.fields p).unframed
    change (unpackWord (ringQuery (packets p zeros l)).2 0).toNat = 3
    rw [eq]
    unfold index
    simp only [stream,block,query_word 1 (by decide) _ (show 0 < 8 * 1 by decide)]
    rfl
  exact throughSteps run (throughHash call.atHash ne (throughSteps call.prep read))

#print axioms throughHash
#print axioms throughScan
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
