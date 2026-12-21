import Uniform2754ChainLateProofDpOffer
import Uniform2754ChainLateProofDpNextOff
import Uniform2754ChainLateProofDpResolution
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

theorem offer_action {d : Fin j} {act : Action n} {S J : Finset (Fin n)} {m : ℕ}
    {D : Type} (T : Action n → D → Prop) (c : Bool) (h : Hist) (e : D)
    (plan : admissibleStops k x y a r) (route : takes k x y a d act)
    (res : Resolution k x y a d.val h.pending m J)
    (live : h.live = (retained k x y a d.val).card)
    (survive : S = retained k x y a d.val ∩ retained k x y a (d.val+1))
    (pick : T act e) :
    actionOffered T c d.val h S.card m (counted k x y a (lowerDate j d.val) d.val)
      (occupied k x y a d.val) j e := by
  cases act with
  | idle =>
    refine .inl ⟨?_,pick⟩
    rw [allowIdle,Bool.or_eq_true,res.serves,decide_eq_true_eq,live]
    exact idle_reason plan d route
  | single i center hit =>
    have freshMem : i ∈ fresh k x y a d.val := by rw [route.1]; exact mem_singleton_self _
    exact offer_single T c _ _ _ _ _ _ _ e i center hit (fresh_off freshMem)
      (fun old => direct_age plan old freshMem) pick
  | duo q =>
    have pair : a d = .inr q := route.2
    obtain ⟨ne,mem⟩ := pairRestart plan d pair
    have lo : lowerDate j d.val ≤ d.val := by unfold lowerDate; split <;> omega
    have stay : retained k x y a d.val ⊆ retained k x y a (d.val+1) :=
      fun _ m => (pairCenter plan d pair m).1
    refine offer_duo T c _ _ _ _ _ _ _ e q ?_ ?_ (fun b => next_off plan (mem b).2)
      (fun b old => pair_age plan lo d.isLt.le old (mem b).2 (pending_subset plan _)) pick
    · rw [survive,inter_eq_left.mpr stay,live]
    · cases c; exact ne; exact ne.symm

#print axioms offer_action
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
