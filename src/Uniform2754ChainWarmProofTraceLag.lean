import Uniform2754ChainWarmProofTraceSleepInt
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Forward.RoundedRates.Send
namespace Sleep
open Assignment
open PhysicalSum.ChainRim.Temperature (atRates)
structure Fits (q : ℕ) (e : Ticket) : Prop where
  live : e.count+e.arrivals ≤ q
  follow : e.follow ≤ e.count
  recent : e.recent ≤ q-(e.count+e.arrivals)
  special : e.special ≤ e.recent
  late : e.late ≤ e.arrivals

def ageRate (N R live lag s p y c : ℕ) :=
  atRates (N-lag-p) (R-s+lag) (live-c) c y

theorem standbyLag {e : Ticket} {q : ℕ} (ok : Fits q e) (s p y i c : ℕ)
    (hs : s ≤ e.count-e.follow) (hi : i ≤ e.recent)
    (hc : c ≤ e.follow+e.arrivals) :
    standby e q s p y i c = ageRate (q-(e.count+e.arrivals)) (e.count-e.follow)
      (e.follow+e.arrivals) (e.recent-i) s p y c := by
  obtain ⟨h₁,h₂,h₃,_,_⟩ := ok
  unfold standby delayed ageRate
  dsimp only
  congr 1 <;> omega

theorem paidZero {e : Ticket} {D : EndCharges} {v : Mask} {c : ℕ} (h : e.follow+e.arrivals < c) :
    paid e D v c = 0 := by
  unfold paid
  apply sum_eq_zero
  intro k hk
  simp only [mem_filter,mem_range] at hk
  omega

def lagMat (N R follow arrivals late : ℕ) (D : EndCharges) (v : Mask)
    (s p y lag : ℕ) :=
  ∑ c ∈ range 7,
    (∑ k ∈ (range (follow+arrivals+1)).filter (fun k => min 6 k = c),
        D v follow arrivals late k) *
      ageRate N R (follow+arrivals) lag s p y c

def lagRow (e : Ticket) (q : ℕ) (D : EndCharges) (v : Mask) (s p y : ℕ) :=
  constant e s p * ∑ i ∈ range (e.recent+1), (ages e q p i:ℚ) *
    lagMat (q-(e.count+e.arrivals)) (e.count-e.follow) e.follow e.arrivals e.late D v s p y (e.recent-i)

theorem lagRowEq {e : Ticket} {q : ℕ} (ok : Fits q e) (D : EndCharges) (v : Mask)
    (s p y : ℕ) (hs : s ≤ e.count-e.follow) :
    folded e q D v s p y = lagRow e q D v s p y := by
  have sizeEq : size (recent e.recent e.special) = e.recent := by
    simp only [size,recent,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    have := ok.special
    omega
  unfold folded lagRow lagMat
  rw [sizeEq]
  congr 1
  apply sum_congr rfl
  intro i hi
  congr 1
  apply sum_congr rfl
  intro c _
  rw [mem_range] at hi
  by_cases h : c ≤ e.follow+e.arrivals
  · rw [standbyLag ok s p y i c hs (by omega) h]
    rfl
  have z : paid e D v c = 0 := paidZero (by omega)
  rw [z,zero_mul]
  unfold paid at z
  rw [z,zero_mul]

#print axioms lagRowEq
