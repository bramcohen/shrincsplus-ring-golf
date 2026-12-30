import Uniform2752LargeFirstTrialPrice

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Batch Donor UnionLaw Refresh Contacts.Sieve.Large
open InteriorFold.Bands.Boundary
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {q h : ℕ} {L Y : Type} [Fintype L] [Fintype Y]

variable (P : Plan q) (k : Fin 3) (j : ℕ) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (δ : Fin h → Shift)
    (D : Finset (List Arc)) (r : Ticket) (M : Fin 11 → Miss)
    (names : Draws k q → L → Finset Y) (live : Draws k q → L → Prop)
    (keep : L → (xs : List Arc) → Fin xs.length → Fin q → Prop)

variable (d : ℕ) (β : ℚ) (cost : PriceList P k j r M)


def priced (share cap : ℚ) : Prop :=
  ∃ cost : PriceList P k j r M,
    (∀ xs ∈ D, nearTag xs = d →
      ∀ m ∈ plans (Event.path k r) (routeDates (Event.path k r) j M xs) j T,
      ∀ a ∈ Contacts.Sieve.Small.supported (P.len xs) univ,
        ((jointRecords P k j t S δ r M names live keep xs m a).card : ℚ) /
          Fintype.card (Draws k q) ≤ share * cost xs m a) ∧
    taggedPrice P k j K T D r M d β cost ≤ cap

theorem priced_le (share cap : ℚ) (pos : 0 ≤ β) (nn : 0 ≤ share)
    (h : priced P k j t S K T δ D r M names live keep d β share cap) :
    trialBill P k j t S K T δ D r M names live keep d β ≤ share * cap := by
  obtain ⟨fee,count,le⟩ := h
  exact (trial_tag_price P k j t S K T δ D r M names live keep d β fee share pos count).trans
    (mul_le_mul_of_nonneg_left le nn)

#print axioms priced_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
