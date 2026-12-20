import Uniform2754LatePrefixPhysicalMode
import Uniform2754LatePrefixSingleJoin

/-! The unweighted move descriptor associated with a physical completion.
The integer weights are applied when summing over possible choices. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ}

def descriptor (i mode : ℕ) (pending : Bool) (d : Check) (pair : Bool)
    (added : ℕ) (used : Bool) : Move :=
  ⟨i + (mode == 2).toNat + joined d, pair, added,
    pending || decide (d = .leave), d, 1, 0, used⟩

def addedAt (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :=
  let flag := freshAt k x y tr t
  match atTime tr t with
  | none => 0
  | some (.inl (i,_)) => (flag i).toNat
  | some (.inr p) =>
    (flag (p (Event.turn x t))).toNat + (flag (p (!(Event.turn x t)))).toNat

def physicalMove (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :=
  descriptor (survivors k x y tr t).card (modeOf x y tr t) (queued tr t)
    (decision k x y tr t) (paired tr t) (addedAt k x y tr t) (atTime tr t).isSome

theorem accurate_move (h : Legal k x y tr) (t : ℕ) :
    Accurate k x y tr t (physicalMove k x y tr t) := by
  have size : (physicalMove k x y tr t).center = (active k x y tr (t+1)).card := by
    rw [center_next h,direct_joins h,(mode_spec h t).2.2.1]
    have eq (a : ℕ) : (a == 2) = decide (a = 2) := by by_cases h : a = 2 <;> simp [h]
    simp only [physicalMove,descriptor,eq]
  refine ⟨size,?_,?_,rfl⟩
  · rw [size,busy_size h]
    rfl
  · simp only [physicalMove,descriptor,addedAt]
    cases e : atTime tr t with
    | none => simp [uses_idle e]
    | some a =>
      cases a with
      | inl q =>
        obtain ⟨i,z⟩ := q
        exact (single_added z e).symm
      | inr p => exact (pair_added h e (Event.turn x t)).symm

variable {s : State} {μ : Fin n → ℕ} {p : ℚ}
theorem legal_advance (z : Core k x y tr t s μ p) (h : Legal k x y tr)
    (hj : j < 44) (le : t ≤ j)
    (rest : ∀ i ∉ busy k x y tr t, ∃ H fee,
      Dormant k x j H (observed k x y tr t i) fee ∧ H (y i))
    {a d : List (Fin n)} (ids : Tracks (active k x y tr t) μ s.marks a d) :
    let r := rowFor k n j
    let m := splitAt μ (survivors k x y tr t) a s.marks
    let S := s.reset r t
    let v := physicalMove k x y tr t
    Core k x y tr (t+1) (target r t S m v)
      (advanceMask r t ((calendar k x y tr).helpers t) μ)
      (p * multiplier rankPrice r t S m v) :=
  z.advance h hj le rest ids _ (accurate_move h t)

#print axioms legal_advance
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
