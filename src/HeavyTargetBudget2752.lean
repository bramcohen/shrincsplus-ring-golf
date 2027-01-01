import HeavyTargetGroups2752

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

namespace Target
open GuardPower.Exchange
open PhysicalRanks
variable (v : Data) (k : Fin 3) (j : ℕ) (l : Timeline)

theorem fixed_bound (q : ℕ) (G : ℚ) (B : Core k → ℚ) (hj : j < 36)
    (h : ∀ x : Core k, Split v k j l (take j hj x.2) (initial k q (l 0).fromState * G) (B x)) :
    avg B ≤ preGuard v k q j l * G := by
  let A := initial k q (l 0).fromState * G
  let P : Values := fun f a => A * total v k j l f a
  have le : ∀ x, B x ≤ conditional v j P (take j hj x.2) :=
    fun x => split_le v k j l (h x)
  refine ((avgMono le).trans_eq (target_avg v j k hj P)).trans_eq ?_
  unfold P
  rw [mix_scale,pre_mix v k j l q hj]
  unfold A
  ring

variable {q : ℕ} (s : Source q) (e : ℕ) (b : Bool) (R : Bool → ℕ)

def FixedGroups (hj : j < 36) :=
  ∀ (n : Fin 5) (d : Fin n.val → ↥shifts) (x : Core k),
    Split v k j l (take j hj x.2)
      (initial k q (l 0).fromState * ((R (endFlag l) : ℚ)/2048)^n.val)
      (fixedTarget k (trial s k j e b l) (endCount l) n d x)

theorem cost_bound (hj : j < 36) (h : FixedGroups v k j l s e b R hj) :
    CostBound s k j e b l v R := by
  intro n d
  rw [priced_eq]
  exact fixed_bound v k j l q _ _ hj (h n d)

end Target

#print axioms Target.fixed_bound
#print axioms Target.cost_bound
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
