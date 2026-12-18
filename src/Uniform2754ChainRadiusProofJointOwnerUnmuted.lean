import Uniform2754ChainRadiusProofJointOwnerBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open Paired.Duty
open Bands.Cohorts.ChainRim.Adjusted.Tight MenuDP
set_option maxHeartbeats 1500000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1500000

def topDiv (x R c : ℕ) := (x * R + c - 1) / c
theorem topDivEnough (x R c : ℕ) (hr : 0 < R) (hc : 0 < c) :
    (x:ℚ)/c ≤ (topDiv x R c:ℚ)/R := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hc) (Nat.cast_pos.mpr hr)]
  rw [←Nat.cast_mul,←Nat.cast_mul]
  apply Nat.cast_le.mpr
  unfold topDiv
  rw [mul_comm _ c]
  have t := Nat.mod_add_div (x*R+c-1) c
  have u := Nat.mod_lt (x*R+c-1) hc
  omega

def basicWords (n : ℕ) (d : Fin 4) (m : Mask) (R : ℕ) : Tariffs :=
  fun b s A p t bit D k =>
    topDiv (directTable (2^500) n d m s b A p t bit D k) R (common (2^500) n)

theorem basicCheck (n : ℕ) (d : Fin 4) (m : Mask) (s R : ℕ) (hr : 0 < R) :
    FirstCheck n d m s R (basicWords n d m R) := by
  intro b lim A ha p hp t ht bit D hd k hk hot cold
  have hc : 0 < common (2^500) n := by
    unfold common Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.denominator MenuDP.precision
    positivity
  exact topDivEnough _ R _ hr hc

def unmuted (R : ℕ) (B : TariffBook) : TariffBook :=
  fun i n d inc fst m μ => if μ=0 then basicWords n d m R else B i n d inc fst m μ

def PositivePaid (R : ℕ) (B : TariffBook) :=
  ∀ i n d incoming first, 3 ≤ n → n ≤ 28 →
  ∀ m ∈ Paired.Duty.selected d incoming first, ∀ s μ,
    let f := (Partial.due incoming d m).card
    0 < μ → f ≤ μ → μ ≤ 2*f → s+μ ≤ n →
      TariffCheck n (Event.width i) d m s μ R (B i n d incoming first m μ)

theorem emptyEligible :
    ∀ (d : Fin 4) (i f : Bool) (m : Mask), m ∈ Paired.Duty.selected d i f →
      (Partial.due i d m).card=0 → m ∈ Bands.first d := by decide +kernel

theorem unmutedPaid {R : ℕ} (hr : 0 < R) {B : TariffBook} (h : PositivePaid R B) :
    TariffBookPaid R (unmuted R B) := by
  intro i n d inc fst lo hi m hm s μ f low high cap
  unfold unmuted
  split
  · rename_i e
    subst μ
    exact firstCheckPaid lo hi (emptyEligible d inc fst m hm (by omega)) (basicCheck n d m s R hr)
  exact h i n d inc fst lo hi m hm s μ (by omega) low high cap

theorem positiveOf {R : ℕ} {B : TariffBook} (h : TariffBookPaid R B) : PositivePaid R B :=
  fun i n d inc fst lo hi m hm s μ _ => h i n d inc fst lo hi m hm s μ
#print axioms unmutedPaid
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
