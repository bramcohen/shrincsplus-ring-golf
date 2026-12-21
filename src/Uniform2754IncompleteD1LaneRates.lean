import Uniform2754IncompleteD1Activation
import Uniform2754IncompleteD1Factors

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix

namespace LoadFamily
open _root_.Uniform2754.D1.Fresh

def atLoad (r : Row) (q : ℕ) : Row := {r with lanes := q}

def uniformAt (r : Row) (t : ℕ) (s : State) := t < r.start ∨ s.group = 7

theorem totalFlat {r : Row} {t : ℕ} {s : State} (h : uniformAt r t s)
    (q date dist size : ℕ) (a : Bool) (le : a = true → size ≤ q) :
    s.total (atLoad r q) t a date dist size =
      size * point r.width date dist (a && decide (t < r.start)) := by
  unfold State.total
  dsimp only
  change (if !a || size ≤ (if s.group = 7 then q else 2*s.group) then _ else _) = _
  by_cases no : (!a || decide (size ≤ (if s.group = 7 then q else 2*s.group))) = true
  · rw [if_pos no]
    rfl
  rw [if_neg no]
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,not_or] at no
  have yes : a = true := by cases a <;> simp_all only [not_true_eq_false, false_and]
  rcases h with lt | eq
  · have z := Nat.le_of_not_ge no.2
    change (if s.group = 7 then q else 2*s.group) * point r.width date dist
      (a && decide (t < r.start)) + (size - (if s.group = 7 then q else 2*s.group)) *
      point r.width date dist true = _
    rw [yes,decide_eq_true lt,Bool.true_and,←Nat.add_mul,Nat.add_sub_of_le z]
  · exfalso
    exact no.2 (by simpa [eq] using le yes)

theorem slotRatio (r : Row) (s : State) (q : ℕ) (a : Bool) :
    (s.slots (atLoad r q) a : ℚ) =
      (if a then 1 else (s.count-s.busy : ℕ) : ℚ) * _root_.Uniform2754.D1.Fresh.draw s.count a.toNat q := by
  cases a <;> simp [State.slots,atLoad, _root_.Uniform2754.D1.Fresh.draw,Nat.descFactorial_succ]

def pairFactor (s : State) (a b : Bool) : ℚ :=
  ((s.count-s.busy).descFactorial ((!a).toNat+(!b).toNat) : ℚ)

theorem pairRatio (r : Row) (s : State) (q : ℕ) (a b : Bool) :
    (s.slots (atLoad r q) a : ℚ) * secondSlots (atLoad r q) s a b =
      pairFactor s a b * _root_.Uniform2754.D1.Fresh.draw s.count (a.toNat+b.toNat) q := by
  cases a <;> cases b <;>
    simp [State.slots,atLoad, _root_.Uniform2754.D1.Fresh.draw,secondSlots,pairFactor,Nat.descFactorial_succ,mul_comm]

#print axioms totalFlat
#print axioms pairRatio
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
