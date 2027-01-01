import Uniform2752LargeFirstReadNet
import Uniform2752LargeFirstTrialPriced
import Uniform2752LargeFirstTrialAllowance

/-! From counts on the finite physical record sets to the two
concrete account budgets. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Batch Donor UnionLaw Refresh Contacts.Sieve.Large
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {q h : ℕ} (p : Tariff) (P : Plan q) (k : Fin 3) (j : ℕ) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (δ : Fin h → Shift)
    (D : Finset (List Arc)) (r : Ticket)

variable {L : Type} [Fintype L] (c : Change) (front : ℚ)
    (labels : L → Fin 11 → Option (Fin q)) (live : Draws k q → L → Prop)
    (keep : L → (xs : List Arc) → Fin xs.length → Fin q → Prop) (d : ℕ) (β : ℚ)

def historyPrices : Prop :=
  ∀ y, let M := p.historyMask k t (Event.path k r) c y
    p.shiftCost k q j t h (Event.path k r) c y = p.appliedCost k q j t h c M →
    priced P k j t S K T δ D r M (p.nameSet k q t r c labels y) live keep d β
      (Retained.Prefix.share (Event.width k) q S.card)
      (front * ((p.terminalRate t : ℚ) / 2048)^h * (∏ z, p.netPrice k t c j z (M z)) *
        ∏ a, (1 / (p.volume k t r c y a : ℚ)))

theorem budget_of_priced (size : S.card = (t.state 0).1.val) (pos : 0 ≤ β)
    (price : p.historyPrices P k j t S K T δ D r c front labels live keep d β) :
    p.trialBudget P k j t S K T δ D r c front labels live keep d β := by
  intro y M ok
  rw [p.net_total k t r c y q j h M front,← size]
  apply priced_le
  · exact pos
  · unfold Retained.Prefix.share
    positivity
  exact price y ok

#print axioms budget_of_priced
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
