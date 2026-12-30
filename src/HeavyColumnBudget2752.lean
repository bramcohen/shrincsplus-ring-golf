import HeavyColumnEnvelope2752
import HeavyColumnMiddle2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff
open GuardPower.Exchange
attribute [local irreducible] Finset.univ
set_option maxRecDepth 18000

variable {q : ℕ} (s : Source q) (k : Fin 3) (j e : ℕ) (b : Bool)
  (f : Timeline)

theorem trial_mean :
    avg (trial s k j e b f) = routeMass k j (s.gate j) (s.charge e j b) f := by
  rw [avgCongr (unpack q),avgProd]
  simp only [trial,Equiv.apply_symm_apply,routeMass]

def CostBound (v : Data) (R : Bool → ℕ) :=
  GuardPower.Exchange.Budget k (trial s k j e b f) (preGuard v k q j f)
    (endCount f) (R (endFlag f))

theorem position_of_cost (v : Data) (R : Bool → ℕ) (h : CostBound s k j e b f v R) :
    Nonempty (Position s k j e b f v R) := by
  let w := trial s k j e b f
  have size : ∀ a, 0 < w a → (GuardPower.Exchange.centers k a).card = endCount f :=
    end_count s k j e b f
  have cover := paid k w (endCount f) size
  refine ⟨⟨positions k w (endCount f),fun n d => (cover n d).stable,
    fun n d => (cover n d).pos,fun n d => (cover n d).pays,h,?_⟩⟩
  rw [← trial_mean]
  exact unguarded k w _ _ _ size h

#print axioms trial_mean
#print axioms position_of_cost
end WordTariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
