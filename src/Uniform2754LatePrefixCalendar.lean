import Uniform2754LatePrefixErase
import Uniform2754LatePrefixDates

/-! A rank calendar determined solely by a trace and routes. Active lanes
are tested on an unserved idle date unless the active count exceeds three.
An explicit direct send always tests exactly its newly observed lane. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset RankMask
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

namespace Prefix
variable (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j)

def central (i : Fin n) (t : ℕ) :=
  (Event.path k (y i)).site t = (Event.path k x).site t

def active (t : ℕ) := univ.filter fun i => live (central k x y i) (logAt tr i) t

def stays (t : ℕ) := ∀ i ∈ active k x y tr t, central k x y i (t+1)

def free (x : Ticket) (tr : Trace n j) (t : ℕ) :=
  (∃ i, pending tr i t) ∧ Event.turn x t = Event.turn x (t-1)

def atTime (tr : Trace n j) (t : ℕ) : Option (Action n) :=
  if ht : t < j then tr ⟨t,ht⟩ else none

def groupTest (t : ℕ) := (active k x y tr t).card ≤ 3 ∧
  (t = j ∨ (t < j ∧ atTime tr t = none ∧ ¬ free x tr t ∧ stays k x y tr t))

def sends (tr : Trace n j) (t : ℕ) (i : Fin n) := atTime tr t = some (.inl (i,false))

def calendar : Calendar (Fin n) where
  helpers t := if groupTest k x y tr t then active k x y tr t else univ.filter (sends tr t)
  need t := t < j ∧ (groupTest k x y tr t ∨ ∃ i, sends tr t i)
  miss t := t = j ∧ groupTest k x y tr t

theorem calendar_ok
    (single : ∀ t < j, ∀ i, sends tr t i → Event.digits x t ≤ Event.digits (y i) t)
    (idle : ∀ t < j, atTime tr t = none → ¬ free x tr t → stays k x y tr t →
      ∃ i ∈ active k x y tr t, Event.digits x t ≤ Event.digits (y i) t)
    (last : ∀ i ∈ active k x y tr j, Event.digits (y i) j < Event.digits x j) :
    (calendar k x y tr).tests.ok (vectorOf x) (vectorOf ∘ y) := by
  apply Calendar.sufficient
  · intro t _ h
    obtain ⟨lt,h⟩ := h
    unfold Calendar.hit
    simp only [calendar]
    by_cases g : groupTest k x y tr t
    · rw [if_pos g]
      obtain ⟨_,none,no,stay⟩ := g.2.resolve_left lt.ne
      exact idle t lt none no stay
    · rw [if_neg g]
      obtain ⟨i,hi⟩ := h.resolve_left g
      exact ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩, single t lt i hi⟩
  · intro t _ h pass
    obtain ⟨rfl,g⟩ := h
    obtain ⟨i,hi,c⟩ := pass
    simp only [calendar,if_pos g] at hi
    exact (last i hi).not_ge c

/-- The choices of rank values used to represent the routes do not
affect which masks are compiled. -/
def dummy (r : RawRoute) : Ticket := (r,0)

theorem calendar_route :
    calendar k (dummy x.1) (fun i => dummy (y i).1) tr = calendar k x y tr := rfl

#print axioms calendar_ok
#print axioms calendar_route
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
