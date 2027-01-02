import HeavyHistoryGroups2752
import HeavyColumnFinal2752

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

open GuardPower.Exchange PhysicalRanks
variable (v : Data) (k : Fin 3) (j : ℕ) (l : Timeline)

def Assigned (q : ℕ) (mass G : ℚ) :=
  ∃ P : Values, mass ≤ mix v j P ∧ ∀ f a, used v j f a →
    Groups v k j l f a (P f a) (initial k q (l 0).fromState * G)

theorem assigned_le (q : ℕ) (mass G : ℚ) (hj : j < 36)
    (h : Assigned v k j l q mass G) :
    mass ≤ preGuard v k q j l * G := by
  obtain ⟨P,le,groups⟩ := h
  let A := initial k q (l 0).fromState * G
  refine le.trans ((mix_le v j P (fun f a => A * total v k j l f a)
    (fun f a u => groups_le v k j l f a (groups f a u))).trans_eq ?_)
  rw [mix_scale,pre_mix v k j l q hj]
  unfold A
  ring

variable {q : ℕ} (s : Source q) (e : ℕ) (b : Bool) (R : Bool → ℕ)

def AssignedAll :=
  ∀ (n : Fin 5) (d : Fin n.val → ↥shifts),
    Assigned v k j l q (priced k (trial s k j e b l) (endCount l) n d)
      (((R (endFlag l) : ℚ)/2048)^n.val)

theorem budget (hj : j < 36) (h : AssignedAll v k j l s e b R) :
    CostBound s k j e b l v R := by
  intro n d
  exact assigned_le v k j l q _ _ hj (h n d)

#print axioms assigned_le
#print axioms budget
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
