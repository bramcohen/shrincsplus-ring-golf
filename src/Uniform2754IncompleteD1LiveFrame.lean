import Uniform2754IncompleteD1WaitingSet
import Uniform2754IncompleteD1PhysicalCover
import Uniform2754IncompleteD1Advance
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open LateCount.Full.Alive LateCount.Full.Alive.Prefix LateCount.Full.Alive.Prefix.LoadFamily
variable {q t : ℕ} {j : Fin 44} {k : Fin 3} {z : ℕ × ℕ}
variable {u : LateCount.Full.Alive.Prefix.Frame q j.val}

/-- All positive completions of a frame share a funding record, the current
active lanes, and the ordered pair waiting for its second turn. -/
structure LiveFrame (k : Fin 3) (j : Fin 44) (z : ℕ × ℕ) (t : ℕ) (u : LateCount.Full.Alive.Prefix.Frame q j.val) where
  nn : 0 ≤ u.factor
  reset : afterReset k j t u.state
  funds : Funding q
  view : LateCount.Full.Alive.Prefix.Frame.Exposure k t u
  mask : view.mask = funds.mask
  track : ∃ retired, Tracks view.activeSet funds.mask u.state.marks view.marked retired
  freshPick : ∀ d ≥ t, funds.pick d = none
  owner : ∀ x x', u.P x → u.P x' → Event.owner k x = Event.owner k x'
  turns : ∀ x x', u.P x → u.P x' → ∀ d < t, Event.turn x d = Event.turn x' d
  fixed : ∀ i ∈ view.activeSet ∪ pairSet view.waiting, FixedAt k t (u.H i)
  dates : Fin q → ℕ
  paid : ∀ x y b, 0 < classBill k j q z b x y → LateCount.Full.Alive.Prefix.Frame.holds t u x y b →
    let a : RouteCase q j := (x.1,fun i => (y i).1,b)
    Funded k a funds t u ∧
    view.activeSet = LateCount.Full.Alive.Prefix.active k x y b t ∧
    view.waiting = waitingAt x b t ∧
    dates = LateCount.Full.Alive.Prefix.observed k x y b t

theorem LiveFrame.support (v : LiveFrame k j z t u) : supported k j z t u :=
  ⟨v.nn,v.funds,fun x y b pos h => (v.paid x y b pos h).1⟩

def LiveFrame.first (k : Fin 3) (j : Fin 44) (z : ℕ × ℕ)
    (o : Fin (Event.width k)) (S : Finset (Fin q)) :
    LiveFrame k j z 0 (LateCount.Full.Alive.Prefix.Frame.first k o S) := by
  refine ⟨zero_le_one,fun h => False.elim (Nat.not_lt_zero _ h),initialFunding q,
    exposureRoot k o S,rfl,?_,fun _ _ => rfl,?_,?_,?_,fun _ => 0,?_⟩
  · change ∃ retired, Tracks S (fun _ => 0) {} [] retired
    exact ⟨[],rfl,rfl,.nil,.nil,by simp,by simp,by simp,by simp⟩
  · intro x x' hx hx'
    exact Eq.trans (show Event.owner k x = o from hx) (show Event.owner k x' = o from hx').symm
  · intro _ _ _ _ _ h
    omega
  · intro i hi
    change i ∈ S ∪ (∅ : Finset (Fin q)) at hi
    rw [union_empty] at hi
    refine ⟨(exposureRoot (j:=j) k o S).ready i hi,?_⟩
    intro y y' hy hy'
    change ownerLane k (fixedOwner k o) S i y at hy
    change ownerLane k (fixedOwner k o) S i y' at hy'
    rw [ownerLane,if_pos hi] at hy hy'
    apply Fin.ext
    have eq := congrArg Fin.val (hy.trans hy'.symm)
    exact eq
  intro x y b _ h
  refine ⟨fundedRoot k o S x y b h.1 h.2.1,?_,rfl,rfl⟩
  have owner : Event.owner k x = o := h.1
  have hy : Uniform2754.HighSource.history (ownerLane k (fixedOwner k o) S) y := h.2.1
  rw [←ownerExact] at hy
  change S = LateCount.Full.Alive.Prefix.active k x y b 0
  rw [LateCount.Full.Alive.Prefix.active_zero]
  change matchSet k (fixedOwner k o) y = S at hy
  unfold matchSet at hy
  rw [owner,←fixed_eq k o]
  exact hy.symm

#print axioms LiveFrame.support
#print axioms LiveFrame.first
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
