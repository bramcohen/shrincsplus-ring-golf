import HeavyVisitCost2752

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

def hops : ℕ → List (Fin n) → List Hop
  | _, [] => []
  | t, w :: ws => ⟨leg k u a t w,release w⟩ :: hops (release w) ws

theorem dates_eq (t : ℕ) (ws : List (Fin n)) :
    tailDates (hops k u a release t ws) = covered u release ws := by
  induction ws generalizing t with
  | nil => rfl
  | cons w ws ih =>
    rw [hops,tailDates,covered,ih] <;> rfl

theorem chain_ok (ha : a ∈ W) (t : ℕ) (ws : List (Fin n)) (site : sameAt k W a t)
    (ok : chain k u f tested W a release t ws) :
    followsTape (path k) W (tapeHorizon tested) t (hops k u a release t ws) ∧
      affords (hops k u a release t ws) (ws.map (u.amount f)) := by
  induction ws generalizing t with
  | nil => exact ⟨trivial,trivial⟩
  | cons w ws ih =>
    rw [chain] at ok
    obtain ⟨segment,lt,price,rest⟩ := ok
    obtain ⟨go,pay⟩ := ih (release w) (finish k W a ha segment) rest
    rw [hops,List.map_cons,followsTape,affords]
    exact ⟨⟨rfl,lt,segment.le,segment.horizon,
      fun y hy => congrArg Fin.val (site y hy),
      fun y hy => congrArg Fin.val (segment.site y hy),segment.bits,go⟩,
      leg_price k u f a t w price,pay⟩
end Visits

end Target.Owners

#print axioms Target.Owners.Visits.dates_eq
#print axioms Target.Owners.Visits.chain_ok
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
