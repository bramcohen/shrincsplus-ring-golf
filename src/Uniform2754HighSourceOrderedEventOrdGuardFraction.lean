import Uniform2754HighSourceOrderedEventOrdGuardCounts

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice

def bgCount (w : GuardWord) (J : Atoms) : ℕ :=
  510 * (2039 + allowance J 0 2 + allowance J 1 2 + allowance J 2 4) +
    avoids (arriveDigits w) J

theorem split_mass (P : Prop) [Decidable P] (a b : ℚ) :
    (if P then a+b else 0) = (if P then a else 0) + (if P then b else 0) := by
  split <;> simp

theorem bg_fraction (w : GuardWord) (J : Atoms) :
    (∑ s : Atoms, if Disjoint s J then digitsBackground w s else 0) =
      (bgCount w J : ℚ) / (510 * 2048) := by
  have ha : (∑ s : Atoms, if Disjoint s J then law (arriveDigits w) s / 2048 else 0) =
      (avoids (arriveDigits w) J : ℚ) / 510 / 2048 := by
    have hd : (Fintype.card Residual : ℚ) = 510 := by norm_num [Residual,Fintype.card_prod]
    rw [←hd,←avoid_fraction,sum_div]
    apply sum_congr rfl
    intro s _
    split <;> simp
  have he : (∑ s : Atoms, if Disjoint s J then
      (if s = ∅ then (2039:ℚ)/2048 else 0) else 0) = 2039/2048 := by
    rw [sum_eq_single (∅ : Atoms)]
    · simp
    · intro s _ hs
      simp [hs]
    simp
  simp only [digitsBackground,split_mass,sum_add_distrib,ha,he]
  have h := single_fraction J
  have a := h 0 2
  have b := h 1 2
  have d := h 2 4
  simp only [Nat.cast_ofNat] at a b d
  rw [a,b,d]
  unfold bgCount
  push_cast
  ring

#print axioms bg_fraction
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
