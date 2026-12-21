import Uniform2754ChainLateProofDpSchedule
import Uniform2754ChainLateProofDpLast
import Uniform2754ChainLateProofDpTerminalMasks
import Uniform2754ChainLateProofDpEvaluate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {a : Schedule n j}
    {r : Fin n → ℕ}
open CensusDp

theorem last_pending (plan : admissibleStops k x y a r) :
    1 < (restart k x y a j).card ↔ (restart k x y a j).card ≠ 0 := by
  have empty : fresh k x y a j = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨d,hd,_⟩ := fresh_direct plan hi
    omega
  have eq := restart_count plan j
  rw [pending_count plan,empty,card_empty] at eq
  split at eq <;> omega

theorem final_state (plan : admissibleStops k x y a r) (long : 12 ≤ j) (coarse : Bool) :
    let h := stateAt coarse k x y a j
    h = finalHistory k x y (encode k x y a)
      (historySet (encode k x y a) (resetDate j) (j+1)).card h.bucket h.liveMasks h.deadMasks := by
  have early : startDate j < j := by unfold startDate CensusDp.base; split <;> omega
  have eq : startDate j = resetDate j := by
    unfold startDate resetDate CensusDp.base
    omega
  have last := counted_last plan (l:=resetDate j) (by omega)
  simp only [stateAt,registers,finalHistory,encode,Fin.val_last,if_neg (not_le.mpr (show resetDate j < j by omega)),
    last_pending plan,eq,last]
  congr 2 <;> exact Subsingleton.elim _ _

theorem schedule_final (plan : admissibleStops k x y a r) (long : 12 ≤ j)
    {p : Profile} {s : Finset (Fin n)} (real : realizes k x y p (encode k x y a) s)
    (coarse : Bool) {price : List ℕ → List ℕ → ℕ → Bool → ℚ}
    (hp : Prices j (eligibility k x y a) price) :
    let h := stateAt coarse k x y a j
    finalOp j price p.recent p.high p.mid h =
      finalWeight j h * closeCost j (eligibility k x y a) j := by
  let h := stateAt coarse k x y a j
  let C := retained k x y a j
  let A := eligibility k x y a
  have group : A j = if C.card ≤ 3 then C else ∅ := by
    rw [show A = eligibility k x y a from rfl,eligibility,dif_neg (lt_irrefl _),if_pos rfl]
    rfl
  have perm := terminal_masks (A:=A) (j:=j) h C rfl rfl rfl group
  have pr := hp j le_rfl (.inr rfl) _ _ perm
  rw [decide_eq_true (Eq.refl j)] at pr
  have fin := trace_finalOp long real h.bucket h.liveMasks h.deadMasks
    (live_length A (j/4) j C) price
  have eq : h = _ := final_state plan long coarse
  change finalOp j price p.recent p.high p.mid h = finalWeight j h * closeCost j A j
  rw [←pr,eq]
  exact fin

#print axioms schedule_final
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
