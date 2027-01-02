import Uniform2752LargeFirstPaidJoint
import Uniform2752LargeFirstPositionCap

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Tariff
open Contacts PhysicalRanks Paths Batch Donor UnionLaw Refresh
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def paidTrial (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (z : Trial k q) :=
  paidMass P k j b t z.1 S K T z.2

theorem paid_le_trial (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) :
    paidMean P k j b t S K T ≤
      cappedBill (relSites k) 0 (paidTrial P k j b t S K T) * ((Event.width k ^ q : ℕ) : ℚ) := by
  have dist {A : Type} [Fintype A] (f : A → ℚ) (x : ℚ) :
      avg (fun a => f a * x) = avg f * x := by
    unfold avg
    rw [← sum_mul,div_mul_eq_mul_div]
  unfold paidMean
  rw [dist (fun r => ∑ M, routeMean P k j b t r M S K T)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact le_trans (avg_order fun r => joint_paid P k j b t r S K T)
    (pool_target (finalSites k) (fun r => (Event.path k r).site 44)
      (fun r => paidMass P k j b t r S K T))

theorem paid_trial_price (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (z : ℕ) (B : ℚ)
    (paid : ∀ n : Fin 5, ∀ d : Fin n.val → Shift,
      positionMass (relSites k) 0 d (paidTrial P k j b t S K T) ≤
        ((z : ℚ) / 2048)^n.val * B) :
    paidMean P k j b t S K T ≤
      guardPrice guardCounts (t.state (Fin.last 11)).1.val z * B *
        ((Event.width k ^ q : ℕ) : ℚ) := by
  refine (paid_le_trial P k j b t S K T).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine price_from_positions (relSites (q := q) k) 0 (t.state (Fin.last 11)).1.val z
    (paidTrial P k j b t S K T) ?_ ?_ B paid
  · intro v
    unfold paidTrial
    exact paid_nonneg P k j b t v.1 S K T v.2
  intro v live
  unfold relSites
  rw [center_zero]
  exact paid_count P k j b t v.1 S K T v.2 live

def paidPositionCap (p : Tariff) (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool)
    (K : Consts) (T : ℕ → Terms) : Prop :=
  ∀ t, admissible k q e t → ∀ S : Finset (Fin q), S.card = (t.state 0).1.val →
    ∀ n : Fin 5, ∀ d : Fin n.val → Shift,
      positionMass (relSites k) 0 d (paidTrial P k j b t S K T) ≤
        ((p.terminalRate t : ℚ) / 2048)^n.val * p.available k q e j t

theorem covers_of_paid_positions (p : Tariff) (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool)
    (hj : j < 36) {z u d : ℕ} (vz : Wave.valid q z) (book : Wave.Cyclic.Book q z u d)
    (K : Consts) (hu : 0 < K.weight)
    (check : ∀ s, s < 36 → j < s →
      Sieve.Later.Words.complete K q ((Wave.coverage q z u d).getD s 0) = true)
    (cap : p.paidPositionCap P k e j b K (termList K q z u d)) :
    p.covers P k e j b := by
  refine covers_of_paid p P k e j b hj vz book K hu check fun t ht S hs => ?_
  refine (paid_le_mean P k j b t S K _ hj).trans ?_
  exact (paid_trial_price P k j b t S K _ _ _ (cap t ht S hs)).trans_eq
    (scale_available p k q e j t)

end Tariff
#print axioms Tariff.paid_le_trial
#print axioms Tariff.paid_trial_price
#print axioms Tariff.covers_of_paid_positions
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
