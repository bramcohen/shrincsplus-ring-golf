import SignLogCompareReport2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.KeygenPath (queryTrace)
open Alias29.U2752.Signer.Scan
open Attached (Layer revealSteps advanceCost)
open Attached.Route (Request Report Following)
open Uniform2752.Digest (Place)
open Issue (Prefix Ready)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

def Reports (h : Hash) (v s : MachineState) (l : Layer) (target : ℕ)
    (p base chosen : Place) (cap : ℕ) : Prop :=
  ∃ t i, Prefix image h (stop l) s t i ∧ Report retryExtra p l s t ∧
    ((evalWithAnswerFn h (run v l target base)).1.pc = successPC l →
      t.getReg .x10 = 1 ∧
      (∀ q ∈ queryTrace h (run v l target chosen), q ∈ queryTrace h (run v l target base)) ∧
      (∀ u j, Issue.TreePath h l t u j → j ≤ 684 * Attached.Route.depth p l + 682 →
        readTarget u = readTarget (evalWithAnswerFn h (run v l target chosen)).1)) ∧
    ((evalWithAnswerFn h (run v l target base)).1.pc ≠ successPC l →
      t.getReg .x10 = 0) ∧
    i + (684 * Attached.Route.depth p l + 682) ≤ cap

variable {h : Hash} {s t w v old decoded : MachineState} {l : Layer}
    {p base chosen : Place} {i b n k target : ℕ}

variable {cap j : ℕ}

theorem Reports.enter (d : Reports h v s l target p base chosen cap)
    (req : Request retryExtra old decoded p n k l s)
    (path : Prefix image h (stop l) w s j) (fr : LowerFrame w s)
    (room : j + cap ≤ b) (small : b ≤ CYCLE_LIMIT) :
    Compare h v w l target base chosen (After h old decoded p n k l) b := by
  obtain ⟨t,i,run,rep,pass,fail,cost⟩ := d
  exact compare_report req (path.trans run) fr rep pass fail (by omega) small

theorem Reports.top (d : Reports h v s .ht2 0 p base chosen b)
    (req : Request retryExtra old decoded p n k .ht2 s) (small : b ≤ CYCLE_LIMIT) :
    Compare h v s .ht2 0 base chosen (After h old decoded p n k .ht2) b :=
  d.enter req Prefix.refl ⟨fun _ _ => rfl,fun _ _ => rfl⟩ (by omega) small

theorem After.ht1 (prev : After h old decoded p n k .ht2 target w)
    (build : ∀ s, Request retryExtra old decoded p n k .ht1 s → readTarget s = target →
      Reports h v s .ht1 target p base chosen cap)
    (room : revealSteps .ht2 + advanceCost .ht2 + cap ≤ b) (small : b ≤ CYCLE_LIMIT) :
    Compare h v w .ht1 target base chosen (After h old decoded p n k .ht1) b := by
  obtain ⟨_,s,path,fr,req,eq⟩ := prev
  exact (build s req eq).enter req path fr room small

theorem After.ht0 (prev : After h old decoded p n k .ht1 target w)
    (build : ∀ s, Request retryExtra old decoded p n k .ht0 s → readTarget s = target →
      Reports h v s .ht0 target p base chosen cap)
    (room : revealSteps .ht1 + advanceCost .ht1 + cap ≤ b) (small : b ≤ CYCLE_LIMIT) :
    Compare h v w .ht0 target base chosen (After h old decoded p n k .ht0) b := by
  obtain ⟨_,s,path,fr,req,eq⟩ := prev
  exact (build s req eq).enter req path fr room small

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry
