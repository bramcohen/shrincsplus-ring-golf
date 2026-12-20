import Uniform2754LatePrefixExtra
import Uniform2754LatePrefixSticky
import Uniform2754LatePrefixPack

/-! Interpret the final flags using the last observation of each lane.
An old flag can outlive its release. On the compulsory dates it cannot. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {s : State} {t : ℕ} {i : Fin n}

def finalExtra (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :=
  ∃ i ∉ active k x y tr (j+1), observed k x y tr (j+1) i = t+1 ∧
    2 ≤ (gap k x (y i) (t+1)).natAbs

theorem final_touch (eq : observed k x y tr (j+1) i = t+1) :
    t ≤ j ∧ i ∈ touched k x y tr t := by
  have facts := lastObs_bound (central k x y i) (logAt tr i) (j+1)
  unfold observed at eq
  rw [eq] at facts
  exact ⟨Nat.le_of_succ_le_succ facts.1,mem_touched.mpr facts.2.1⟩

theorem final_sub (e : finalExtra k x y tr t) : extraAt k x y tr t := by
  obtain ⟨i,_,eq,big⟩ := e
  exact ⟨i,(final_touch eq).2,big⟩

theorem final_late (h : Legal k x y tr) (le : t ≤ j) (late : j ≤ t+8)
    (e : extraAt k x y tr t) : finalExtra k x y tr t := by
  obtain ⟨i,hit,big⟩ := e
  obtain ⟨eq,off⟩ := late_observation h le late hit big
  exact ⟨i,off,eq,big⟩

def Recorded (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j)
    (t : ℕ) (s : State) :=
  Signals (rowFor k n j) t s (extraAt k x y tr) (working k x y tr)

theorem Recorded.step (h : Recorded k x y tr t s) (legal : Legal k x y tr)
    (eq : s.center = (active k x y tr t).card) (m : Marks) :
    let r := rowFor k n j
    Recorded k x y tr (t+1) (target r t (s.reset r t) m (physicalMove k x y tr t)) := by
  have center : (s.reset (rowFor k n j) t).center = (active k x y tr t).card := by
    unfold State.reset; split <;> exact eq
  exact Signals.advance (Signals.reset h) m _ (move_extra legal t) (signal_trace legal t center)

theorem Recorded.last (h : Recorded k x y tr (j+1) s) :
    s.flags.testBit 3 = true ↔ ∃ i, (rowFor k n j).block < observed k x y tr (j+1) i := by
  have sub (u : ℕ) (e : extraAt k x y tr u) : working k x y tr u := by
    obtain ⟨i,mem,_⟩ := e
    exact ⟨i,mem_union.mpr (.inl mem)⟩
  rw [Signals.current h sub]
  constructor
  · rintro ⟨u,lo,le,w⟩
    obtain ⟨i,hi⟩ := working_observed w
    exact ⟨i,lt_of_le_of_lt lo (hi.resolve_right (not_lt.mpr le))⟩
  · rintro ⟨i,hi⟩
    cases eq : observed k x y tr (j+1) i with
    | zero => omega
    | succ u =>
      obtain ⟨le,mem⟩ := final_touch eq
      exact ⟨u,by omega,le,i,mem_union.mpr (.inl mem)⟩

#print axioms Recorded.last
#print axioms final_late
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
