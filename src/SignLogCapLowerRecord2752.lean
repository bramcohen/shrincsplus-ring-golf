import SignLogCapLowerPending2752
import SignLogCapLowerPairHash2752
import SignLogCapLowerHash2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.OwnerMatched.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall
open Tip (matched codeBase)
open LowerFrames (seekPC tipPC)
open TopHash
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {l : Layer} {s : MachineState}

theorem pair_record (h : Hash) (pc : s.pc = TopSeek.loc (seekPC l) (matched l))
    (pair : PairReady s) (space : Space s) :
    ∃ v, FixedSegment SignerLog.image h (fun u => u = pending l v) s 1 59 ∧
      Parsed s v (h (packet (pairWords s))) (s.getReg .x17) (s.getReg .x18) ∧ Space v := by
  have call := pair_call pc pair
  obtain ⟨reply,out⟩ := pair_reply pc pair (h (packet (pairWords s)))
  obtain ⟨valid,_,_⟩ := space.move out.toFrame
  have save := write (l := l) (s := pairResult s (codeBase l) (h (packet (pairWords s)))) rfl valid
  let v := pairResult s (codeBase l) (h (packet (pairWords s)))
  have ask : FixedSegment SignerLog.image h (fun u => u = pending l v)
      (pairState s (codeBase l)) 1 46 := by
    have price : (hashInput (pairState s (codeBase l))).blocks + 0 = 1 := by rw [call.input]; rfl
    rw [← price]
    refine .hash call.op call.ports.mode call.valid ?_
    rw [call.input]
    exact .steps (reply.trans save) (FixedSegment.next
      (post := fun u => u = pending l v) (s := pending l v) rfl)
  exact ⟨v,.steps call.prep ask,out,valid⟩

theorem leaf_record (h : Hash) (pc : s.pc = tipPC l) (ready : TipReady s) (space : Space s) :
    ∃ v, FixedSegment SignerLog.image h (fun u => u = pending l v) s
      (Tip.blocks l) (30 + Tip.Meter.tailCost l + 32) ∧
      Tip.Draw.Reduced h l s v ∧ Space v := by
  obtain ⟨v,path,out⟩ := Tip.Meter.draw h pc ready
  obtain ⟨valid,_,_⟩ := space.move out.frame
  have pos : v.pc = codeBase l + 236 := out.parsed.pc.trans (by cases l <;> rfl)
  have save := write pos valid
  refine ⟨v,?_,out,valid⟩
  refine path.bind (b' := 0) (o' := 32) ?_
  intro t eq
  subst t
  exact .steps save (FixedSegment.next (post := fun u => u = pending l v)
    (s := pending l v) rfl)

#print axioms pair_record
#print axioms leaf_record
end Alias29.U2752.OwnerMatched.Meter
