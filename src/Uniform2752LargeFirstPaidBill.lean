import Uniform2752LargeFirstRouteCap

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts Paths Batch Start Contacts.Sieve.Large
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

theorem route_labels_sum (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (a : Bucket q) (r : Ticket) (M : Fin 11 → Miss) (K : Consts) (T : ℕ → Terms) :
    routeLabels P k j b t a r M K T =
      ∑ xs ∈ routes with triple xs = b, oneLabel P k j xs t a r M K T := by
  by_cases h : summaryTests k j t a r M
  · simp only [routeLabels,oneLabel,if_pos h]
  simp only [routeLabels,oneLabel,if_neg h,sum_const_zero]

def routeQuote (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) :=
  ∑ xs ∈ routes with triple xs = b, oneQuote P k j xs t r M S K T

theorem label_mean (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms)
    (hj : j < 36) :
    avg (fun a => if occupiedBy (unpackTicket k) (Event.owner k r) a = S then
        maskRate (Event.tapes k a) (Event.path k r) M * routeLabels P k j b t a r M K T else 0) ≤
      routeQuote P k j b t r M S K T := by
  let g := fun xs a => if occupiedBy (unpackTicket k) (Event.owner k r) a = S then
        maskRate (Event.tapes k a) (Event.path k r) M * oneLabel P k j xs t a r M K T else 0
  let D := routes.filter fun xs => triple xs = b
  refine le_trans (b := ∑ xs ∈ D, avg (g xs)) ?_
    (sum_le_sum fun xs _ => one_capped P k j xs t r M S K T hj)
  have eq : ∑ xs ∈ D, avg (g xs) = avg (fun a => ∑ xs ∈ D, g xs a) := by
    unfold avg
    rw [← sum_div,sum_comm]
  rw [eq]
  apply le_of_eq
  apply congrArg avg
  funext a
  rw [route_labels_sum,mul_sum]
  by_cases h : occupiedBy (unpackTicket k) (Event.owner k r) a = S <;> simp [g,D,h]

end Refresh
namespace Refresh
open Contacts Paths Batch Start
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

theorem paid_schedule_labels (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (K : Consts) (T : ℕ → Terms) (r : Ticket) (a : Bucket q) :
    routeSchedule (fun _ _ _ => false) P k j b t K T r a ≤
      ∑ M, maskRate (Event.tapes k a) (Event.path k r) M * routeLabels P k j b t a r M K T := by
  rw [mask_average k a r (p := Event.tapes k a) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun M => routeLabels P k j b t a r M K T)]
  exact avg_order fun _ => byRoute_labels P k j b t a r _ K T

theorem paid_schedule_quote (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (hj : j < 36) :
    Start.fiber (unpackTicket k) (Event.owner k r) S (routeSchedule (fun _ _ _ => false) P k j b t K T r) /
        ((Event.width k ^ q : ℕ) : ℚ) ≤
      ∑ M, routeQuote P k j b t r M S K T := by
  have h := fiber_average (unpackTicket k) (Event.owner k r) S (routeSchedule (fun _ _ _ => false) P k j b t K T r)
  rw [Fintype.card_fin] at h
  rw [← h]
  exact avg_gate _ _ (fun M a => maskRate (Event.tapes k a) (Event.path k r) M *
    routeLabels P k j b t a r M K T) _ (paid_schedule_labels P k j b t K T r)
    (fun M => label_mean P k j b t r M S K T hj)

end Refresh
namespace Tariff
open Contacts Paths Batch Refresh Start
open Uniform2752InteriorBandTariff

/-- This price includes the full owner mass. The fixed set S specifies
exactly which labels begin on the target. -/
def paidBill {q : ℕ} (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) : ℚ :=
  avg fun r => (∑ M, routeQuote P k j b t r M S K T) * ((Event.width k ^ q : ℕ) : ℚ)

theorem covers_of_paid {q : ℕ} (p : Tariff) (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool)
    (hj : j < 36) {z u d : ℕ} (vz : Wave.valid q z) (book : Wave.Cyclic.Book q z u d)
    (K : Consts) (hu : 0 < K.weight)
    (check : ∀ s, s < 36 → j < s →
      Sieve.Later.Words.complete K q ((Wave.coverage q z u d).getD s 0) = true)
    (cap : ∀ t, admissible k q e t → ∀ S : Finset (Fin q), S.card = (t.state 0).1.val →
      paidBill P k j b t S K (termList K q z u d) ≤
        (((Event.width k - 1)^(q-(t.state 0).1.val) : ℕ) : ℚ) *
          scheduleBill (p.rates k) Rank.alphabet p.initial k q e j t) :
    p.covers P k e j b := by
  intro t ht S hs
  refine (route_fiber (fun _ _ _ => false) P k e j b t S vz book K hu check).trans
    (le_trans ?_ (cap t ht S hs))
  unfold paidBill
  apply avg_order
  intro r
  have width : 0 < Event.width k := lt_of_le_of_lt (Nat.zero_le _) (Event.owner k r).isLt
  exact (div_le_iff₀ (by positivity : (0 : ℚ) < ((Event.width k ^ q : ℕ) : ℚ))).mp
    (paid_schedule_quote P k j b t r S K _ hj)

end Tariff
#print axioms Refresh.label_mean
#print axioms Refresh.paid_schedule_quote
#print axioms Tariff.covers_of_paid
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
