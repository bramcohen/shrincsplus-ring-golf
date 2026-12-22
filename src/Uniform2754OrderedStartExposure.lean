import Uniform2754OrderedStartTicket
import Uniform2754HighSourceExposure
import Uniform2754HighSourceAssigned

namespace Uniform2754.OrderedStart.Pivot
open Finset
open _root_.Short2755.Primary.RootGame.Alias29
open _root_.Alias29.Digest (Ticket)
open Reentry Contacts Reentry.Uniform2754.HighSource
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option Elab.async false
set_option maxRecDepth 18000

variable {I : Type} [DecidableEq I] {xs : List (Cover.Mark I)}
    {f : FrameOf} {p : Tapes I} {d b j : ℕ} {k : Fin 3} {P : Ticket → Prop}

def pool (P : Ticket → Prop) := univ.filter P

def siteMass (k : Fin 3) (P : Ticket → Prop) (b : ℕ) :=
  weight (Event.path k) (pool P) (pool P).card b

theorem massTotal (k : Fin 3) (P : Ticket → Prop) (b : ℕ) :
    ∑ z, siteMass k P b z ≤ 1 := by
  unfold siteMass weight
  rw [←sum_div,←Nat.cast_sum,←card_eq_sum_card_fiberwise
    (f:=fun x => (Event.path k x).site b) (fun _ _ => mem_univ _)]
  exact div_self_le_one _

/-- Unmarked owners need no fixed starting site. This works also when
the conditioning predicate selects no tickets. -/
theorem siteMassBound (h : Exposed k d P) (lo : d ≤ b) (hi : b ≤ 46) (z : Site) :
    siteMass k P b z ≤ base (b-d) := by
  let w := min (b-d) 11
  have endEq : b-w+w=b := by unfold w; omega
  have count := Wide.pointCount k (a:=b-w) (n:=w) (by omega)
    (min_le_right _ _) z P (h _ (by unfold w; omega) _)
  rw [endEq] at count
  unfold siteMass weight pool
  rw [filter_filter]
  by_cases pos : (univ.filter P).card = 0
  · rw [pos,Nat.cast_zero,div_zero]
    exact baseNN _
  have hp : (0:ℚ) < (univ.filter P).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero pos)
  rw [base,div_le_div_iff₀ hp (by positivity),one_mul]
  exact_mod_cast count

/-- All marker requirements on one key are exposed at its last visit. -/
def seen {n : ℕ} (k : Fin 3) (w : Contacts.Path) (j : ℕ)
    (xs : List (Cover.Mark (Fin n))) (i : Fin n) (x : Ticket) :=
  ∀ z ∈ xs, z.key = i → matchesAt k w j z x

theorem seenExposure {n : ℕ} {xs : List (Cover.Mark (Fin n))} {p : Tapes (Fin n)}
    (e : Cover.Complete f p (j+1) 11 xs) (hi : j < 26) (k : Fin 3)
    (w : Contacts.Path) (i : Fin n) :
    Exposed k (j+1+depth xs i) (seen k w j xs i) := by
  intro a ha u x r hx z hz key
  have h := atLast e z hz
  rw [key] at h
  have lim := bounded e i
  unfold matchesAt
  rw [Wide.start k x a r (by omega) (by omega)]
  exact hx z hz key

#print axioms siteMassBound
#print axioms seenExposure
end
end Uniform2754.OrderedStart.Pivot
