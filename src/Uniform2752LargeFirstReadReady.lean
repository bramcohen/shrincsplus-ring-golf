import Uniform2752LargeFirstReadAccount
import Uniform2752LargeFirstReadRoom

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 10000
open BoundaryFrame UnionLaw Contacts.Sieve.Large Contacts.Sieve.Small
open Uniform2752InteriorBandTariff
namespace Board

open Donor

variable {q h : ℕ} {L N : Type} [Fintype N] [DecidableEq N] [Subsingleton N]
    (P : Plan q) (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline) (S : Finset (Fin q))
    (δ : Fin h → Shift) (r : Ticket) (M : Fin 11 → Miss) (c : Change)
    (labels : L → Fin 11 → Option (Fin q)) (x : p.History k t c)
    (fallback : Fin q) (date : N → ℕ) (near : L → N → Fin q) (b : ℕ)
    (K : Consts) (T : ℕ → Terms) (D : Finset (List Arc)) (d : ℕ) (β : ℚ)

local notation "U" => paidDates j M c
local notation "w" => Event.path k r

def ready {p : Tariff} {k : Fin 3} {t : Timeline} {c : Change} (r : Ticket) (x : p.History k t c) : Prop :=
  ∀ a, 7-k.val ≤ (p.extraPoint k t r c x a).start

theorem unpaid (hide : ∀ y : Bundle P, Positions y → Prop)
    (bad : ¬ ready r x) :
    taggedPrice P k j K T D r M d β (fun xs m a =>
      jointCost P p k j t S δ r M c labels x xs m a fallback date near (hide ⟨xs,a⟩) b) = 0 := by
  have zero (xs : List Arc) (m : ↥(routeDates w j M xs) → Refresh.Pick)
      (a : Fin (P.len xs) → Marker) :
      jointCost P p k j t S δ r M c labels x xs m a fallback date near (hide ⟨xs,a⟩) b = 0 := by
    unfold jointCost rowCost
    exact if_neg fun h => bad h.1.2
  simp [taggedPrice,zero]

theorem bill_of_ready (hide : ∀ y : Bundle P, Positions y → Prop)
    (pos : 0 ≤ β) (en : ∀ xs ∈ D, Enumerated xs)
    (fixed : ∀ xs ∈ D, nearTag xs = d → routeDates w j M xs = U)
    (hc : timed c) (ok : passing j t M) (unit : (p.rates k).price j = 1)
    (front : ℚ) (nn : 0 ≤ front)
    (funded : ready r x → (D.filter fun xs => nearTag xs = d).Nonempty →
      Nonempty (Account P p k j t δ r M c x date b K T D d β front)) :
    taggedPrice P k j K T D r M d β (fun xs m a =>
      jointCost P p k j t S δ r M c labels x xs m a fallback date near (hide ⟨xs,a⟩) b) ≤
      front * ((p.terminalRate t : ℚ) / 2048)^h * (∏ z, p.netPrice k t c j z (M z)) *
        ∏ y, (1 / (p.volume k t r c x y : ℚ))
    := by
  by_cases hit : (D.filter fun xs => nearTag xs = d).Nonempty
  case neg =>
    rw [taggedPrice,not_nonempty_iff_eq_empty.mp hit,sum_empty]
    exact mul_nonneg (mul_nonneg (mul_nonneg nn (by positivity))
      (prod_nonneg fun _ _ => net_nonneg ..)) (prod_nonneg fun _ _ => by positivity)
  by_cases ok' : ready r x
  · exact account_bill P p k j t S δ r M c labels x fallback date near b K T D d β
      hide pos en fixed hc ok unit front (funded ok' hit).some
  rw [unpaid P p k j t S δ r M c labels x fallback date near b K T D d β hide ok']
  exact mul_nonneg (mul_nonneg (mul_nonneg nn (by positivity))
    (prod_nonneg fun _ _ => net_nonneg ..)) (prod_nonneg fun _ _ => by positivity)

#print axioms bill_of_ready
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
