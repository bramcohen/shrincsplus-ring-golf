import Uniform2754ChainLateProofDpResolvedLive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n}
variable {a : Schedule n j} {r : Fin n → ℕ}
open CensusDp

def Action.code (live i : ℕ) (serves : Bool) : Action n → ℕ
  | .idle => if !serves && i = live && 0 < live && live ≤ 3 then 2 else 3
  | .single _ center hit => if hit then 3 else if center then 1 else 0
  | .duo _ => 3

theorem single_code (C V : Finset (Fin n)) (i : Fin n) (s c u : Bool)
    (off : i ∉ C) (join : ({i} : Finset _) ∩ V = (Action.single i c u).joiners) :
    testCode C V ((Action.single i c u).mask C V s) = (Action.single i c u).code C.card (C ∩ V).card s := by
  have mem : i ∈ V ↔ i ∈ (Action.single i c u).joiners := by rw [←join]; simp
  cases u
  · cases c
    · have no : i ∉ V := by simpa [Action.joiners] using mem
      simp [Action.mask,Action.code,testCode,off,no]
    · have yes : i ∈ V := by simpa [Action.joiners] using mem
      simp [Action.mask,Action.code,testCode,off,yes]
  · simp [Action.mask,Action.code,testCode]

theorem resolved_code {d : Fin j} {act : Action n} {pend : Bool} {m : ℕ} {S J : Finset (Fin n)}
    (plan : admissibleStops k x y a r) (h : takes k x y a d act)
    (res : Resolution k x y a d.val pend m J)
    (survive : S = retained k x y a d.val ∩ retained k x y a (d.val+1)) :
    testCode (retained k x y a d.val) (retained k x y a (d.val+1)) (eligibility k x y a d.val) =
      act.code (retained k x y a d.val).card S.card (pend && m = 0) := by
  rw [←takes_mask h res.serves,survive]
  cases act with
  | idle => exact idle_code _ _ _
  | duo q => simp [Action.mask,testCode,Action.code]
  | single i c u =>
    apply single_code
    · have hi : i ∈ fresh k x y a d.val := by rw [h.1]; exact mem_singleton_self _
      exact (mem_filter.mp (mem_sdiff.mp hi).1).2.2
    · exact takes_joiners plan h

#print axioms resolved_code
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
