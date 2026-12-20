import Uniform2754LatePrefixRankTicket

/-! Compile a calendar of rank conditions into physical four-digit masks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

namespace RankMask
variable {I : Type} [DecidableEq I]

def date (b : Fin 11) (s : Fin 4) := 4 * b.val + s.val

theorem digitDate (x : Ticket) (b : Fin 11) (s : Fin 4) :
    Event.digits x (date b s) = digitAt b.val (vectorOf x b) s.val := by
  unfold Event.digits vectorOf
  rw [ordinaryAt _ _ b (by unfold date; omega)]
  unfold digitAt
  rw [show date b s % 4 = s.val % 4 by unfold date; omega]

structure Calendar (I : Type) where
  helpers : ℕ → Finset I
  need : ℕ → Prop
  miss : ℕ → Prop

variable (c : Calendar I) (x : Ticket) (y : I → Ticket)

def Calendar.tests : Tests I where
  eligible b i := univ.filter fun s => i ∈ c.helpers (date b s)
  required b := univ.filter fun s => c.need (date b s)
  forbidden b := univ.filter fun s => c.miss (date b s)

def Calendar.hit (t : ℕ) :=
  ∃ i ∈ c.helpers t, Event.digits x t ≤ Event.digits (y i) t

theorem Calendar.covered_iff (b : Fin 11) (s : Fin 4) :
    covered (digitTest b.val) (c.tests.eligible b) (vectorOf x b)
      (fun i => vectorOf (y i) b) s ↔ c.hit x y (date b s) := by
  simp only [Calendar.hit, Calendar.tests, covered, mem_filter, mem_univ, true_and,
    digitTest, digitDate]

theorem Calendar.sufficient
    (pass : ∀ t < 44, c.need t → c.hit x y t)
    (fail : ∀ t < 44, c.miss t → ¬ c.hit x y t) :
    c.tests.ok (vectorOf x) (vectorOf ∘ y) := by
  intro b
  constructor
  · intro s hs
    exact (c.covered_iff x y b s).2
      (pass _ (by unfold date; omega) (mem_filter.mp hs).2)
  · intro s hs hit
    exact fail (date b s) (by unfold date; omega) (mem_filter.mp hs).2
      ((c.covered_iff x y b s).1 hit)

#print axioms Calendar.sufficient
end RankMask
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
