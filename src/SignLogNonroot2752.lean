import SignLogTwins2752

/-! See docs/reduction/SignLogNonroot2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open LowerFrames (tipPC seekPC cut addr w)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

open TopSeek (loc)
open Tip (matched codeBase)
open TopHash (pairState pairWords PairReady)
open OwnerMatched (at_entry request)
open TopTwins (charge endWord)
variable {l : Layer} {s t u : MachineState} {n m : Nat} {h : Hash}

theorem nonroot (h : Hash) (pc : s.pc = loc (seekPC l) (matched l))
    (pair : PairReady s) (table : HT3.Matched.Table s n m) :
    ∃ t k, Prefix image h (stop l) s t k ∧ TracePrefix h (stop l) s t k [request s] ∧
      k ≤ 7*n+51 ∧ OwnerMatched.Inserted (seekPC l) (matched l) s t (h (request s)) n m := by
  obtain ⟨p,q⟩ := pair_call h pc pair
  let a := h (request s)
  let z := writeHash (pairState s (codeBase l)) a
  obtain ⟨u,run,next,f,r⟩ := OwnerMatched.reply (Tip.site l) pc pair table a
  have pos : z.pc = loc (seekPC l) (matched l+14) := by
    change codeBase l + 188 + 4 = _
    rw [← OwnerMatched.shift 14,← at_entry,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have ok : Walk.test (nonrootBlocks l) 29 z.pc := by rw [pos]; cases l <;> decide +kernel
  obtain ⟨x,y⟩ := (Walk.transfer l (old_blocks l) (new_blocks l) ok run le_rfl).2.sound h
  obtain ⟨t,k,last,trace,bound,done⟩ := scan_twins h next f.layout
  refine ⟨t,_,(p.trans x).trans last,(q.trans y).trans trace,?_,OwnerMatched.insert table f r done⟩
  have := charge_le (u.getReg .x7)
  omega

theorem inserted_frame {a : BitVec 256} (table : HT3.Matched.Table s n m)
    (out : OwnerMatched.Inserted (seekPC l) (matched l) s t a n m)
    (node : 0x710e0 ≤ (s.getReg .x4).toNat)
    (upper : (TopHash.slot s).toNat + 32 ≤ 0xff6000) : LowerFrame s t := by
  apply LowerFrame.of_full
  intro x hx
  have band := (away hx).2
  have lo := table.before
  have count := table.count
  refine out.mem x (away_packet hx) ?_ (by omega) ?_
  · intro eq
    rw [eq] at band
    omega
  · intro j hj eq
    have ptr := table.old hj
    have add : (HT3.Matched.old s j + 24).toNat = (HT3.Matched.old s j).toNat + 24 :=
      BitVec.toNat_add_of_lt (by change (HT3.Matched.old s j).toNat + 24 < 2^64; omega)
    rw [eq] at band
    omega

end Alias29.U2752.SignerLog.Scan.PathWindow
