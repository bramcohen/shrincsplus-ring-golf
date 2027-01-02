import HeavyLogSuffix2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace Target.Owners
open GuardPower.Exchange PhysicalRanks
variable {q : ℕ} (k : Fin 3)

namespace Visits
open Donor

variable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] {E : X → X → Prop}
  {b : X → ℚ} {e : X → X → ℚ} {R A : Finset X} {F : Finset (Fin n → Fin q)}
  (u : Log.Budget E b e R A F) (f : Fin n → Fin q) (i : Fin q)
  (tested : Bool) (W : Finset (Tape k)) (a : Tape k) (release : Fin n → ℕ)
variable (S : Finset (Fin q))

def allDates (start : ℕ) :=
  if i ∈ S then Ico 0 start ∪ covered u release (order f i) else covered u release (order f i)

structure LocalVisits (start : ℕ) : Prop where
  steps : Steps k u f i tested W a release
  initial : i ∈ S → Interval k W a tested 0 start
  entry : i ∈ S → ∀ w, First f i w → Gap k u f a start w

theorem permitted (width : u.width = Event.width k) (ha : a ∈ W)
    (start : ℕ) (loc : LocalVisits k u f i tested W a release S start) :
    permits k u f i tested W S (allDates u f i release S start) (order f i) := by
  rw [allDates]
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    apply inside k u f i tested W a release S ha hi start _ (loc.initial hi)
    cases eq : order f i with
    | nil => trivial
    | cons w ws =>
      obtain ⟨first,seg,rest⟩ := head_tail k u f i tested W a release loc.steps eq
      obtain ⟨lt,pay⟩ := loc.entry hi w first
      exact ⟨seg,lt,pay,rest⟩
  rw [if_neg hi]
  cases eq : order f i with
  | nil => exact unused_label k u f i tested W S hi
  | cons w ws =>
    obtain ⟨_,seg,rest⟩ := head_tail k u f i tested W a release loc.steps eq
    exact outside k u f i tested W a release S ha hi width w ws seg rest

theorem covers (width : u.width = Event.width k) (ha : a ∈ W) (hf : f ∈ F)
    (start : ℕ) (loc : LocalVisits k u f i tested W a release S start) :
    ∃ c : Cover k S i tested W (charges (events u.process) u.process.s f i),
      c.U = allDates u f i release S start :=
  price_list k u f i tested W S hf _ (permitted k u f i tested W a release S width ha start loc)
end Visits

end Target.Owners
#print axioms Target.Owners.Visits.permitted
#print axioms Target.Owners.Visits.covers
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
