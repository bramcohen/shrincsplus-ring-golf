import Uniform2752LargeFirstReadZeroCost
import Uniform2752LargeFirstReadNearCost
import Uniform2752LargeFirstReadRoom

/-! The weighted sums below contain no enumeration of positions,
label choices or tape bits. The inequalities are stated separately
so each price can be estimated before summation over histories. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Batch Cases Refresh UnionLaw BoundaryFrame
open Contacts.Sieve.Large
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {q h : ℕ} (P : Plan q) (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (δ : Fin h → Shift)
    (D : Finset (List Arc)) (r : Ticket) (fallback : Fin q) (b : ℕ)

def staticPrice (c : Change) (front : ℚ) (d : ℕ) (β : ℚ)
    (cost : ∀ M, p.History k t c → PriceList P k j r M) : Prop :=
  ∀ y, let M := p.historyMask k t (Event.path k r) c y
    p.shiftCost k q j t h (Event.path k r) c y = p.appliedCost k q j t h c M →
    passing j t M → room q t → taggedPrice P k j K T D r M d β (cost M y) ≤
      front * ((p.terminalRate t : ℚ) / 2048)^h * (∏ z, p.netPrice k t c j z (M z)) *
        ∏ a, (1 / (p.volume k t r c y a : ℚ))

variable (early : j < 36) (adm : FirstCover.admissible k q b t)
    (en : ∀ xs ∈ D, Enumerated xs)
include early adm en

theorem normal_price
    (bound : staticPrice (h := h) P p k j t K T D r .normal p.initial.zero 0 1
      (fun M y => zeroCost P p k j t S δ r M y fallback b)) :
    p.historyPrices P k j t S K T δ D r .normal p.initial.zero
      (fun (_ : Unit) _ => none) (fun _ _ => True) (fun _ _ _ _ => True) 0 1 := by
  intro y M ok
  by_cases test : passing j t M
  case neg => exact rejected P p k j t S K T δ D r M _ _ _ _ _ _ _ _ y test
  by_cases fit : room q t
  case neg => exact crowded P p k j t S K T δ D r M _ _ _ _ _ _ _ _ y p.initial.zero0 fit
  refine ⟨zeroCost P p k j t S δ r M y fallback b,?_,bound y ok test fit⟩
  intro xs hx tag m hm a ha
  exact zero_bound P p k j t S δ r M y fallback b xs m a T early (en xs hx) tag hm ha adm

theorem exit_price (d : Fin 6) (exit : Bool)
    (bound : staticPrice (h := h) P p k j t K T D r (nearChange (Event.path k r) j d exit)
      (p.initial.mass d / 2) (d.val+1) (shareRate k j r d)
      (fun M y => nearCost P p k j t S δ r M d exit y fallback b)) :
    let c := nearChange (Event.path k r) j d exit
    p.historyPrices P k j t S K T δ D r c (p.initial.mass d / 2)
      (fun l => assign l c) (exitTest k j r d exit) (nearTest d) (d.val+1) (shareRate k j r d) := by
  intro c y M ok
  by_cases test : passing j t M
  case neg => exact rejected P p k j t S K T δ D r M _ _ _ _ _ _ _ _ y test
  by_cases fit : room q t
  case neg => exact crowded P p k j t S K T δ D r M _ _ _ _ _ _ _ _ y (div_nonneg (p.initial.mass0 d) (by norm_num)) fit
  refine ⟨nearCost P p k j t S δ r M d exit y fallback b,?_,bound y ok test fit⟩
  intro xs hx tag m hm a ha
  exact near_bound P p k j t S δ r M d exit y fallback b xs m a T early (en xs hx) tag hm ha adm

#print axioms normal_price
#print axioms exit_price
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
