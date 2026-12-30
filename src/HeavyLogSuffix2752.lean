import HeavyLogOrderList2752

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

def Gap (t : ℕ) (w : Fin n) := t < u.date w ∧ (leg k u a t w).delta ≤ extra u f w

structure Steps : Prop where
  interval : ∀ w, f w = i → Interval k W a tested (u.date w) (release w)
  gap : ∀ v w, Next f i v w → Gap k u f a (release v) w

theorem suffix (h : Steps k u f i tested W a release) (v : Fin n) (ws : List (Fin n))
    (hv : f v = i) (ord : ws.Pairwise (· < ·))
    (all : ∀ b, b ∈ ws ↔ v < b ∧ f b = i) :
    chain k u f tested W a release (release v) ws := by
  induction ws generalizing v with
  | nil => trivial
  | cons w ws ih =>
    obtain ⟨⟨lt,hw⟩,before,rest⟩ := remove (fun b => v < b ∧ f b = i) w ws ord all
    have step : Next f i v w := ⟨hv,hw,lt,fun b l r eq => before b r ⟨l,eq⟩⟩
    obtain ⟨gap,pay⟩ := h.gap v w step
    refine ⟨h.interval w hw,gap,pay,ih w hw (List.pairwise_cons.mp ord).2 ?_⟩
    intro b
    rw [rest b]
    exact ⟨fun e => ⟨e.1,e.2.2⟩,fun e => ⟨e.1,lt_trans lt e.1,e.2⟩⟩

theorem head_tail (h : Steps k u f i tested W a release)
    {w : Fin n} {ws : List (Fin n)} (eq : order f i = w :: ws) :
    First f i w ∧ Interval k W a tested (u.date w) (release w) ∧
      chain k u f tested W a release (release w) ws := by
  have ord := sorted f i
  have all := member f i
  rw [eq] at ord
  have full : ∀ b, b ∈ w :: ws ↔ f b = i := fun b => by rw [← eq,all]
  obtain ⟨hw,first,rest⟩ := remove (fun b => f b = i) w ws ord full
  exact ⟨⟨hw,first⟩,h.interval w hw,suffix k u f i tested W a release h w ws hw
    (List.pairwise_cons.mp ord).2 rest⟩
end Visits

end Target.Owners
#print axioms Target.Owners.Visits.suffix
#print axioms Target.Owners.Visits.head_tail
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
