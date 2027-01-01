import HeavyOwnerCap2752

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

variable (s : Source q) (j e : ℕ) (b : Bool) (l : Timeline) (v : Data) (R : Bool → ℕ)

def BySet (hj : j < 36) :=
  ∀ (n : Fin 5) (d : Fin n.val → ↥shifts) (x : Core k),
    (l 0).fromState.2 = 0 → ∀ S : Finset (Fin q), S.card = (l 0).fromState.1.val →
      Split v k j l (take j hj x.2) (((R (endFlag l) : ℚ)/2048)^n.val)
        (restricted k x (billAt k s j e b l n d x) S)

theorem by_set (hj : j < 36) (h : BySet k s j e b l v R hj) :
    CostBound s k j e b l v R := by
  intro n d
  rw [priced_eq]
  let G : ℚ := ((R (endFlag l) : ℚ)/2048)^n.val
  let P : Values := fun f a => G * total v k j l f a
  let K := fun x : Core k => conditional v j P (take j hj x.2)
  have le (x : Core k) : fixedTarget k (trial s k j e b l) (endCount l) n d x ≤
      initial k q (l 0).fromState * K x :=
    bound k s j e b l n d x (K x) fun start S card =>
      split_le v k j l (h n d x start S card)
  refine (avgMono le).trans_eq ?_
  rw [avgTimes]
  have eq : avg K = mix v j P := target_avg v j k hj P
  rw [eq,pre_mix v k j l q hj]
  unfold P
  rw [mix_scale]
  change _ = _ * G
  ring

end Target.Owners

#print axioms Target.Owners.by_set
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
