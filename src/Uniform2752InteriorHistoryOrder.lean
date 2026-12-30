import Uniform2752InteriorBandExclusion
import Uniform2752InteriorBandEdges

/-! A numerical key for the stable block reordering. Only post-first
requests still in their own block can cross another contact. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandOrder
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open BandSites

def postpone (j : Slot) (r : Role) : Bool :=
  match r with
  | .direct t | .outer t | .marker t _ => decide (j < t ∧ t.val/4 = r.date/4)
  | _ => false

def phase (j : Slot) (r : Role) : ℕ :=
  8 * (r.date/4) + (if postpone j r then 4 else 0) + r.date%4

theorem phase_bounds (j : Slot) (r : Role) :
    8 * (r.date/4) ≤ phase j r ∧ phase j r < 8 * (r.date/4 + 1) := by
  unfold phase
  split <;> omega

theorem phase_before {j : Slot} {r t : Role} (lt : r.date/4 < t.date/4) :
    phase j r < phase j t := by
  have hr := (phase_bounds j r).2
  have ht := (phase_bounds j t).1
  omega

theorem phase_cross {j : Slot} {r t : Role} (lt : r.date < t.date)
    (inv : phase j t ≤ phase j r) :
    postpone j r = true ∧ postpone j t = false ∧ t.date ≤ r.date+3 := by
  have same : r.date/4 = t.date/4 := by
    by_contra ne
    exact inv.not_gt (phase_before (by omega : r.date/4 < t.date/4))
  unfold phase at inv
  cases h : postpone j r <;> cases k : postpone j t <;> simp [h,k] at inv ⊢ <;> omega

theorem arrival_before {j : Slot} {r t : Role}
    (a : postpone j r = false) (b : postpone j t = true)
    (same : r.date/4 = t.date/4) : phase j r < phase j t := by
  simp only [phase,a,b,Bool.false_eq_true,if_false,if_true]
  omega

variable {ι Λ : Type} {n : ℕ} (j : Slot) (role : ι → Role) (tag : ι → Fin n)

def sweepRank (x : ι) := phase j (role x) * n + (tag x).val

theorem rank_lt {x y : ι} (lt : phase j (role x) < phase j (role y)) :
    sweepRank j role tag x < sweepRank j role tag y := by
  have h := Nat.mul_le_mul_right n (show (phase j (role x)).succ ≤ phase j (role y) from lt)
  rw [Nat.succ_mul] at h
  unfold sweepRank
  have := (tag x).isLt
  omega

theorem rank_inj {S : Finset ι} (inj : Set.InjOn tag S) :
    Set.InjOn (sweepRank j role tag) S := by
  intro x hx y hy eq
  rcases lt_trichotomy (phase j (role x)) (phase j (role y)) with h|h|h
  · exact ((rank_lt j role tag h).ne eq).elim
  · unfold sweepRank at eq
    rw [h] at eq
    exact inj hx hy (Fin.ext (Nat.add_left_cancel eq))
  · exact ((rank_lt j role tag h).ne eq.symm).elim

theorem label_order {tape : Tape Λ} {recOf : ι → Record Λ} {x y : ι}
    (dx : (recOf x).date = (role x).date) (dy : (recOf y).date = (role y).date)
    (frame : postpone j (role x) = true → postpone j (role y) = false →
      (role y).date ≤ (role x).date + 3 → Framed tape (recOf x) (recOf y))
    (same : (recOf x).label = (recOf y).label) (lt : (role x).date < (role y).date) :
    sweepRank j role tag x < sweepRank j role tag y := by
  apply rank_lt
  by_contra! inv
  obtain ⟨a,b,h⟩ := phase_cross lt inv
  exact (frame a b h).distinct (by omega) (by omega) same

#print axioms phase_bounds
#print axioms phase_before
#print axioms phase_cross
#print axioms arrival_before
#print axioms rank_lt
#print axioms rank_inj
#print axioms label_order
end
end Short2755.Primary.RootGame.Alias29.Contacts.BandOrder
