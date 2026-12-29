import SignLogOwnerFinish2752
import SignLogCompareReport2752

/-! The one-sided issue condition only needs the physical typed
return on a model hit. Include the final HALT in the allowance. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.Signer.Scan.Attached (revealSteps advanceCost)
open Alias29.U2752.Signer.Scan.Attached.Route (Ring)
open Uniform2752.Digest (Place)
open Issue (Prefix ownerStop packedState observe)
open Issue.Opening (Layout TailCode Typed packed_on packed_fetch)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {im : Image} {h : Hash} {s t v old decoded : MachineState} {p : Place}
    {r : Salt} {a : BitVec 256} {target b i n k cap : ℕ}

theorem Issue.Prefix.exit_link {stop : MachineState → Prop}
    (path : Prefix im h stop s t i) : ExitLink im h s t i := by
  have eq := path 0
  rw [Nat.zero_add] at eq
  have state : (observe im h stop i s).1 = t := by
    have e := congrArg Prod.fst eq
    exact e
  have cost : (observe im h stop i s).2 = i := by
    have e := congrArg Prod.snd eq
    exact e
  have link : ExitLink im h s (observe im h stop i s).1 (observe im h stop i s).2 :=
    stopped_link im h stop i s
  rw [state,cost] at link
  exact link

theorem Issue.Opening.Typed.issue (shared : Layout im) (tail : TailCode im)
    (ok : Typed t) (path : Prefix im h ownerStop s t i)
    (cost : i+84846 ≤ b) : Succeeds im h s b := by
  obtain ⟨x,j,body,limit,pc,yes⟩ := Typed.path shared ok h
  have full := (path.trans body).trans (packed_on tail pc yes)
  have last : Succeeds im h (packedState x) 1 := by
    intro fuel hf
    rw [show fuel = fuel - 1 + 1 by omega, execute_halt _ (packed_fetch tail x) rfl,
      if_pos (show (packedState x).getReg .x10 = 0 from rfl),evalWithAnswerFn_pure]
  exact full.exit_link.success last (by omega)

theorem Retry.After.issue_owner (near : Retry.After h old decoded p n k .ht0 target s)
    (shared : Layout image) (tail : TailCode image)
    (build : ∀ w, Ring retryExtra old decoded p n k w → readTarget w = target →
      (evalWithAnswerFn h (owner v r a p target)).2 = some () →
      ∃ t i, Prefix image h ownerStop w t i ∧ Typed t ∧ i+84846 ≤ cap)
    (cost : revealSteps .ht0 + advanceCost .ht0 + cap ≤ b)
    (hit : (evalWithAnswerFn h (owner v r a p target)).2 = some ()) :
    Succeeds image h s b := by
  obtain ⟨_,w,pre,_,ring,eq⟩ := near
  obtain ⟨u,j,body,ok,le⟩ := build w ring eq hit
  exact Typed.issue shared tail ok (pre.trans body) (by omega)

#print axioms Issue.Prefix.exit_link
#print axioms Issue.Opening.Typed.issue
#print axioms Retry.After.issue_owner
end Alias29.U2752.SignerLog.Scan.TargetStages
