import Uniform2752LargeFirstTrialTotal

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

abbrev PriceList :=
  ∀ xs : List Arc, (↥(routeDates (Event.path k r) j M xs) → Refresh.Pick) →
    (Fin (P.len xs) → Contacts.Sieve.Small.Marker) → ℚ

variable (d : ℕ) (β : ℚ) (cost : PriceList P k j r M)

def taggedPrice : ℚ :=
  ∑ xs ∈ D with nearTag xs = d,
    let U := routeDates (Event.path k r) j M xs
    β * ∑ m ∈ plans (Event.path k r) U j T,
      ∑ a ∈ Contacts.Sieve.Small.supported (P.len xs) univ,
        pickCost U K T m * listFee (gaps xs.toFinset) (P.need xs) a * cost xs m a

theorem trial_tag_price (share : ℚ) (pos : 0 ≤ β)
    (count : ∀ xs ∈ D, nearTag xs = d →
      ∀ m ∈ plans (Event.path k r) (routeDates (Event.path k r) j M xs) j T,
      ∀ a ∈ Contacts.Sieve.Small.supported (P.len xs) univ,
        ((jointRecords P k j t S δ r M names live keep xs m a).card : ℚ) /
          Fintype.card (Draws k q) ≤ share * cost xs m a) :
    trialBill P k j t S K T δ D r M names live keep d β ≤
      share * taggedPrice P k j K T D r M d β cost := by
  unfold trialBill taggedPrice
  rw [mul_sum]
  refine sum_le_sum fun xs hxs => ?_
  obtain ⟨mem,tag⟩ := mem_filter.mp hxs
  dsimp only
  rw [mul_left_comm share β]
  apply mul_le_mul_of_nonneg_left _ pos
  rw [sum_div,mul_sum]
  refine sum_le_sum fun m hm => ?_
  rw [sum_div,mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [mul_div_assoc,mul_left_comm share]
  apply mul_le_mul_of_nonneg_left (count xs mem tag m hm a ha)
  apply mul_nonneg
  · exact prod_nonneg fun _ _ => pricePick_nonneg _ _ _
  unfold listFee Contacts.Sieve.Small.weight
  exact prod_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

#print axioms trial_tag_price
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
