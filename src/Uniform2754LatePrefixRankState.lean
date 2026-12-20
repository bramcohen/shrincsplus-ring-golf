import Uniform2754LatePrefixWaiting
import Uniform2754LatePrefixAction

/-! Maintain the rank component of a physical prefix. Each step may
choose a particular listing of the active lane identities. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ}

structure Ranked (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j)
    (t : ℕ) (s : State) (μ : Fin n → ℕ) (p : ℚ) : Prop where
  registered : Registry (active k x y tr t) μ s.marks
  age : MarkAge t (observed k x y tr t) μ
  waitingClear : ∀ i ∈ waiting tr t, μ i = 0
  calendarEq : Matches j t μ (calendar k x y tr)
  cost : accrued (calendar k x y tr).tests j t ≤ p

theorem ranked_start (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j)
    (s : State) (empty : s.marks = {}) :
    Ranked k x y tr 0 s (fun _ => 0) 1 := by
  constructor
  · rw [empty]
    exact Registry.empty _
  · exact fun _ nz => (nz rfl).elim
  · exact fun _ _ => rfl
  · intro _ b eq
    simpa only [eq,Nat.zero_div,Nat.mul_zero] using current_start (calendar k x y tr) b
  · exact le_of_eq (accrued_zero _ _)

theorem Ranked.advance (z : Ranked k x y tr t s μ p) (legal : Legal k x y tr) (hj : j < 44)
    (le : t ≤ j) (count : s.center = (active k x y tr t).card)
    (clear : ∀ i ∈ newUses tr t, μ i = 0)
    {a d : List (Fin n)} (ids : Tracks (active k x y tr t) μ s.marks a d)
    (v : Move) (test : cohort k x y tr t μ v.check) :
    let r : Row := ⟨Event.width k,n,j⟩
    let m := splitAt μ (survivors k x y tr t) a s.marks
    Ranked k x y tr (t+1) (target r t s m v)
      (advanceMask r t ((calendar k x y tr).helpers t) μ)
      (p * multiplier rankPrice r t s m v) := by
  have act : RankAction μ (survivors k x y tr t) s.center v.check
      ((calendar k x y tr).helpers t) (active k x y tr (t+1)) := by
    rw [count,next_union]
    exact RankAction.pendingJoins legal z.waitingClear test
  have thin := ids.thin (S:=survivors k x y tr t) (filter_subset _ _)
  obtain ⟨reg,matchAt,paid⟩ := rank_advance hj le s v thin act rfl z.calendarEq
  refine ⟨reg,z.age.advance,fun _ e => legal.wait_clear _ clear e,matchAt,
    paid.trans (mul_le_mul_of_nonneg_right z.cost ?_)⟩
  unfold multiplier
  dsimp only
  split <;> positivity

#print axioms Ranked.advance
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
