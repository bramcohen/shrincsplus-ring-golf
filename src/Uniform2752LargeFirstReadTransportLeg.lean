import Uniform2752LargeFirstReadTransportHit
import Uniform2752LargeFirstReadPhysicalPort
import Uniform2752RetainedPrefixLeg
import Uniform2752RetainedPrefixWitness

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Contacts.Sieve.Columns Contacts.Sieve.Columns.Fanout Retained
namespace Board

open Donor Fanout
open Contacts.BandSites (directRate outerRate)

theorem scaled_delta (d : Leg) (nz : d.delta ≠ 0) :
    2048 * d.delta = (2 : ℚ)^(11-d.lag) - 1 := by
  have pos : 1 ≤ (2 : ℕ)^(11-d.lag) := Nat.one_le_pow _ _ (by decide)
  rw [d.exact_charge nz,lagCharge,Nat.cast_sub pos]
  push_cast
  ring

theorem direct_delta (d : Leg) (g : Bool) (n : ℕ) (lag : d.lag = n)
    (lo : (if g then 9 else 10 : ℕ) ≤ n) : 2048 * d.delta ≤ directRate g n := by
  by_cases nz : d.delta = 0
  · rw [nz,mul_zero]
    unfold directRate
    split_ifs <;> norm_num
  have hi : n ≤ 10 := by
    have edge := (d.support nz).2.1
    unfold Leg.lag at lag
    omega
  rw [scaled_delta d nz,lag]
  cases g <;> simp only [Bool.false_eq_true,if_false,if_true] at lo <;>
    interval_cases n <;> norm_num [directRate]

theorem outer_delta (d : Leg) (g : Bool) (n : ℕ) (lag : d.lag = n-1)
    (lo : (if g then 9 else 10 : ℕ) ≤ n) : 2048 * d.delta ≤ outerRate g n := by
  by_cases nz : d.delta = 0
  · rw [nz,mul_zero]
    unfold outerRate
    split_ifs <;> norm_num
  have hi : n ≤ 11 := by
    have edge := (d.support nz).2.1
    unfold Leg.lag at lag
    omega
  rw [scaled_delta d nz,lag]
  cases g <;> simp only [Bool.false_eq_true,if_false,if_true] at lo <;>
    interval_cases n <;> norm_num [outerRate]

#print axioms scaled_delta
#print axioms direct_delta
#print axioms outer_delta
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
