import HeavyVisitChain2752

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

def permits (U : Finset ℕ) (ws : List (Fin n)) :=
  ∃ c : Cover k S i tested W (ws.map (u.amount f)), c.U = U

theorem inside (ha : a ∈ W) (hi : i ∈ S) (t : ℕ) (ws : List (Fin n))
    (start : Interval k W a tested 0 t) (ok : chain k u f tested W a release t ws) :
    permits k u f i tested W S (Ico 0 t ∪ covered u release ws) ws := by
  obtain ⟨go,pay⟩ := chain_ok k u f tested W a release ha t ws (finish k W a ha start) ok
  refine ⟨run k S i tested W hi t start.horizon start.bits _ _ go pay,?_⟩
  change Ico 0 t ∪ tailDates (hops k u a release t ws) = _
  rw [dates_eq]

theorem outside (ha : a ∈ W) (hi : i ∉ S) (width : u.width = Event.width k)
    (w : Fin n) (ws : List (Fin n)) (start : Interval k W a tested (u.date w) (release w))
    (ok : chain k u f tested W a release (release w) ws) :
    permits k u f i tested W S (covered u release (w :: ws)) (w :: ws) := by
  obtain ⟨go,pay⟩ := chain_ok k u f tested W a release ha (release w) ws
    (finish k W a ha start) ok
  have le := fresh u f w
  rw [width] at le
  refine ⟨visitAt k S i tested W hi (u.date w) (release w) ((path k a).site (u.date w))
    start.le start.horizon start.site start.bits (u.amount f w) le _ _ go pay,?_⟩
  change Ico (u.date w) (release w) ∪ tailDates (hops k u a release (release w) ws) = _
  rw [dates_eq,covered]

theorem unused_label (hi : i ∉ S) :
    permits k u f i tested W S ∅ [] := ⟨idle k S i tested W hi,rfl⟩

theorem price_list (hf : f ∈ F) (U : Finset ℕ)
    (ok : permits k u f i tested W S U (order f i)) :
    ∃ c : Cover k S i tested W (charges (events u.process) u.process.s f i), c.U = U := by
  unfold events
  rw [u.charges_eq f i hf]
  exact ok
end Visits

end Target.Owners

#print axioms Target.Owners.Visits.inside
#print axioms Target.Owners.Visits.outside
#print axioms Target.Owners.Visits.unused_label
#print axioms Target.Owners.Visits.price_list
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
