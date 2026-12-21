import Uniform2754ChainLateProofDpRouted
import Uniform2754ChainLateProofDpBoxHit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) {x : Ticket} {y : Bucket n}
variable {a : Schedule n j} {r : Fin n → ℕ}
open CensusDp

variable (coarse : Bool) (e : Fin j) (b : Node n j) (s : TurnSlice n) (act : Action n)

def routedLane := act.restrict k (s.lane e.val b) e.val s.site s.turn

theorem routed_fixed (i : Fin n) (off : i ∉ revealed b (routed coarse e b s act)) :
    routedLane k e b s act i = b.cell.lane i := by
  have h : i ∉ b.live ∪ (act.newLanes ∪ pairSet b.pair) ∪ pairSet act.nextPair := off
  simp only [mem_union,not_or] at h
  rw [routedLane,restrict_other k _ _ _ _ act i (by
    simp only [Action.started,mem_union,not_or]; exact ⟨h.1.2.1,h.2⟩)]
  exact slice_off _ _ _ _ (by simp only [activeSet,mem_union,not_or]; exact ⟨h.1.1,h.1.2.2⟩)

theorem slice_stable {z : Trace n j} (desc : describes k coarse e.val b x y a z)
    (route : takes k x y a e act) :
    stableAt k (e.val+1) (s.target e.val b) ∧
    (∀ i, stableAt k (e.val+1) (s.lane e.val b i)) ∧
    (∀ i ∈ act.newLanes, stableAt k e.val (s.lane e.val b i)) := by
  have base (i : Fin n) {t : ℕ} (le : e.val ≤ t) : stableAt k t (b.cell.lane i) := by
    rw [desc.2.2.2.2 i]
    split
    · exact stable_prefix k le _
    · exact stable_inactive k ((previous_spec z i _).1.trans le) _ _
  refine ⟨stable_turn k (by rw [desc.2.2.2.1]; exact stable_prefix k le_rfl _) _,?_,?_⟩
  · intro i
    unfold TurnSlice.lane fixLanes
    split
    · exact stable_turn k (base _ le_rfl) _
    · exact base _ (Nat.le_succ _)
  · intro i m
    rw [←takes_fresh route] at m
    have off : i ∉ activeSet b := by
      rw [activeSet,desc.2.1,pair_set_eq desc.2.2.1]
      exact fresh_off m
    rw [slice_off _ _ _ _ off]
    exact base _ le_rfl

theorem routed_inside (p : Profile) (hj : j < 44) {rebate : Bool}
    (yes : coherent e.val b s k rebate) (d : Sample n j) (cell : withinCell e.val b.cell d)
    (accept : s.accepts e.val b d) (pick : takesAt k p coarse e b act d) :
    stableAt k (e.val+1) (s.target e.val b) ∧
    (∀ i, stableAt k (e.val+1) (routedLane k e b s act i)) ∧
    inside (s.target e.val b) (routedLane k e b s act) d.1 d.2.1 := by
  obtain ⟨u,a,w,desc,route⟩ := pick
  obtain ⟨target,all,fresh⟩ := slice_stable k coarse e b s act desc route
  have hit := slice_inside e.val b s d cell accept
  have h := restrict_ticket hj u w.2.1 route _ hit.2 all fresh
  rw [(yes.2 d cell accept).1,accept.2.1] at h
  exact ⟨target,restrict_stable k _ _ _ _ act all fresh,hit.1,h⟩

#print axioms routed_fixed
#print axioms routed_inside
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
