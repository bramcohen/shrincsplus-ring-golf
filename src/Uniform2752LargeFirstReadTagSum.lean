import Uniform2752LargeFirstTrialPrice

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh UnionLaw BoundaryFrame Contacts.Sieve.Large
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {q : ℕ} (P : Plan q) (k : Fin 3) (j : ℕ) (K : Consts) (T : ℕ → Terms)
    (D : Finset (List Arc)) (r : Ticket) (M : Fin 11 → Miss) (d : ℕ) (β : ℚ)
    (cost : PriceList P k j r M)

abbrev Bundle := Σ xs : List Arc, Fin (P.len xs) → Contacts.Sieve.Small.Marker

def bundles : Finset (Bundle P) :=
  (D.filter fun xs => nearTag xs = d).sigma fun xs =>
    Contacts.Sieve.Small.supported (P.len xs) univ

local notation "w" => Event.path k r

theorem tag_sum (U : Finset ℕ)
    (fixed : ∀ xs ∈ D, nearTag xs = d → routeDates w j M xs = U)
    (g : Bundle P → (↥U → Refresh.Pick) → ℚ)
    (term : ∀ xs ∈ D, nearTag xs = d → ∀ e : routeDates w j M xs = U,
      ∀ m ∈ plans w (routeDates w j M xs) j T,
      ∀ a ∈ Contacts.Sieve.Small.supported (P.len xs) univ,
        β * (pickCost (routeDates w j M xs) K T m *
          listFee (gaps xs.toFinset) (P.need xs) a * cost xs m a) ≤
          g ⟨xs,a⟩ (e ▸ m)) :
    taggedPrice P k j K T D r M d β cost ≤
      ∑ y ∈ bundles P D d, ∑ m ∈ plans w U j T, g y m := by
  rw [taggedPrice,bundles,Finset.sum_sigma]
  refine sum_le_sum fun xs hx => ?_
  obtain ⟨mem,tag⟩ := mem_filter.mp hx
  have e := fixed xs mem tag
  subst U
  dsimp only
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun a ha => ?_
  exact sum_le_sum fun m hm => term xs mem tag rfl m hm a ha

#print axioms tag_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
