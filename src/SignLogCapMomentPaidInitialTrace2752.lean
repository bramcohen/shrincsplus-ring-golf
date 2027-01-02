import SignLogCapIssueRoute2752
import SignLogCapPaidWitness2752
import SignLogCapMomentPaidTimedPrefix2752
import SignLogCapMomentTraceData2752

/-! The actual selected scan and its ordinary route to the HT2 request.
See docs/reduction/SharedPaidInitialTrace2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image sub)
open Signer.Scan (atHash reply Paying)
open Signer.Scan.Attached.Route (Request)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Uniform2752.GiveUp.Phys (selectPhys selectPhys_some)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3400000

variable {entry tree s : MachineState} {h : Hash} {mk : Mark} {fs : History Place}
    {i j : ℕ} {p : Place}

/-- Preserve the exact Paying witness at the end of the selected scan. -/
theorem selected_paid_scan_trace (a : ScanAt entry tree h mk fs i j s)
    (sel : selectPhys mk fs (h (SaltWire.index entry h i)) = some p) :
    ∃ t, Paying s t i (h (SaltWire.index entry h i)) p ∧
      TimedCalls h image (reply s (h (SaltWire.index entry h i))) t [] ∧
      TimedCalls h image s t [SaltWire.index entry h i] := by
  let answer := h (SaltWire.index entry h i)
  have picked : Uniform2752.Digest.pick mk answer = some p := (selectPhys_some sel).1
  obtain ⟨gate,front,pc,frame,mem⟩ := LogCap.route a a.target answer
  have atJump : gate.pc = 0x1360 := by rw [pc,DigestGate.nextPC,picked]; rfl
  obtain ⟨_,_,paid,check,_,_,result⟩ :=
    LogCap.history a a.both.bitmap a.carry.saved.limits a.both.log picked
      (t := gate.setPC 0x1378) rfl (frame.setPC _) (fun addr => mem addr)
  have trace := (front.trans (SignerLog.Scan.jump' atJump)).trans check
  rcases result with ⟨none,_,_⟩ | ⟨_,pay⟩
  · change selectPhys mk fs answer = Option.none at none
    rw [sel] at none
    cases none
  · have tail : TimedCalls h image (reply s answer) paid [] := TimedCalls.of_steps trace
    have call := LogCap.call a
    have query : TimedCalls h image (atHash s) (reply s answer) [SaltWire.index entry h i] :=
      TimedCalls.of_hash call.atHash
    exact ⟨paid,pay,tail,((TimedCalls.of_steps call.prep).trans query).trans tail⟩

theorem selected_initial_trace (x : ShrincsGolf.Input sub.sizes .sign)
    (init : entry = initialState sub .sign x) (a : ScanAt entry tree h mk fs i j s)
    (sel : selectPhys mk fs (h (SaltWire.index entry h i)) = some p) :
    ∃ d u, Request extra s d p (2^25-(i+1)) (26-(j+1)) .ht2 u ∧ Tables u ∧
      TimedCalls h image (reply s (h (SaltWire.index entry h i))) u [] ∧
      TimedCalls h image s u [SaltWire.index entry h i] := by
  obtain ⟨_,pay,tail,scan⟩ := selected_paid_scan_trace a sel
  obtain ⟨d,u,_,_,decode,walk,_,req,tab⟩ := launch_with_decode x init a sel pay
  have rest : TimedCalls h image _ u [] := TimedCalls.of_steps (decode.trans walk)
  exact ⟨d,u,req,tab,tail.trans rest,scan.trans rest⟩

theorem shared_initial_select {D : Finset Query} (sk : SecretKey)
    (tree : Sample D → MachineState) (mark : Sample D → Mark) {x : Sample D}
    (shared : kindAt sub sk tree mark i x = .shared) :
    ∃ p, selectPhys (mark x) (fsAt sub sk tree mark i x) (scanReply sub sk i x) = some p := by
  have nonSkip : physKind sub sk tree mark i x ≠ .skip := by
    intro skip
    unfold kindAt at shared
    rw [skip] at shared
    cases shared
  cases found : selectPhys (mark x) (fsAt sub sk tree mark i x) (scanReply sub sk i x) with
  | none => exact False.elim (nonSkip ((SignerLog.History.kind_skip _ _ _).mpr found))
  | some p => exact ⟨p,rfl⟩

#print axioms selected_paid_scan_trace
#print axioms selected_initial_trace
#print axioms shared_initial_select

end Alias29.U2752.LogCap.Price
