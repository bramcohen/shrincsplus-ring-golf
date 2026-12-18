import Uniform2754ChainWarmProofTraceLagReduced
import Uniform2754ChainWarmProofTraceKeys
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
open Send.Shared
open Assignment

def capAt (q live : ℕ) := if live ≤ 5 then live else min q (blockLimit live)

def allowedLag (q u count lim p : ℕ) (k : LagKey) : Prop :=
  k.2.1 ≤ count ∧ count+k.2.2.1+p+k.1 ≤ q ∧ k.2.2.2 ≤ k.2.2.1 ∧
  k.2.2.1 < u ∧ capAt q (k.2.1+k.2.2.1) = lim

theorem distantSize {q : ℕ} {e : Ticket}
    (hy : e.older ≤ q-(e.count+e.arrivals)-e.recent) (hz : e.flagged ≤ e.older) :
    size (distant (q-(e.count+e.arrivals)) e.recent e.older e.flagged) =
      q-(e.count+e.arrivals)-e.recent := by
  simp only [size,distant,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem matchZero {q u : ℕ} {d : Fin 4} {x : Shared.Label} {p : ℕ} {k : LagKey}
    {e : Ticket} (he : Fits q e)
    (hy : e.older ≤ q-(e.count+e.arrivals)-e.recent) (hz : e.flagged ≤ e.older)
    (hu : e.arrivals < u) (h : ¬ allowedLag q u x.1 x.2.1 p k) :
    lagMatch q d x p k e = 0 := by
  unfold lagMatch
  split
  next a =>
    obtain ⟨hc,hl,_,hk,hr⟩ := a
    have hb := distantSize hy hz
    unfold ages ageCoeff
    split
    next hi =>
      exfalso
      apply h
      have hl' : capAt q (e.follow+e.arrivals) = x.2.1 := hl
      obtain ⟨ha,hf,ht,_,he'⟩ := he
      rw [hb] at hi
      have h₁ : e.follow = k.2.1 := congrArg Prod.fst hk
      have h₂ : e.arrivals = k.2.2.1 := congrArg (fun t => t.2.1) hk
      have h₃ : e.late = k.2.2.2 := congrArg (fun t => t.2.2) hk
      unfold allowedLag
      rw [←h₁,←h₂,←h₃,hl']
      exact ⟨by omega,by omega,by omega,hu,rfl⟩
    simp
  rfl

theorem selectedZero {q u : ℕ} {d : Fin 4} {x : Shared.Label} {p : ℕ} {k : LagKey}
    {r : Marked} {j : ℕ} (hr : Sound r q) (hj : j ≤ r.base.lit)
    (h : ¬ allowedLag q u x.1 x.2.1 p k) :
    selected q u d r j x p k = 0 := by
  unfold selected
  dsimp only
  apply sum_eq_zero
  intro z hz
  simp only [shift]
  apply mul_eq_zero_of_right
  split
  next hu =>
    have he := issued hr hj hz d
    refine matchZero he ?_ ?_ hu h <;> simp only [receipt] <;> omega
  rfl

theorem singletonZero {q u : ℕ} {d : Fin 4} {x : Shared.Label} {p : ℕ} {k : LagKey}
    {s : Marked} (hs : Sound s q) (A : PairCharges)
    (h : ¬ allowedLag q u x.1 x.2.1 p k) :
    singletonTurn q u d A s x p k = 0 := by
  unfold singletonTurn
  dsimp only
  split
  next a =>
    apply sum_eq_zero
    intro z hz
    simp only [shift]
    apply mul_eq_zero_of_right
    split
    next b =>
      have hc : (emit s z).base.lit = x.1 := b.2
      exact mul_eq_zero_of_right _ (selectedZero (emitSound hs hz)
        (show k.2.1 ≤ (emit s z).base.lit by rw [hc];exact a.2) h)
    rfl
  rfl

end Sleep
end Forward.RoundedRates.Send
namespace Forward.RoundedRates.Direct.Inverse.Frames
open Send.Sleep
variable {i : Fin 28}

def neededLag (q : ℕ) (a : Item) :=
  (lags q).filter (fun k => allowedLag q 26 a.1.1 a.1.2.1 a.2.2.1 k ∧ a.2.1+k.2.1 ≤ a.1.1)

def lagCost (T : Frames i) (d : Fin 4) (a : Item) (k : LagKey) :=
  (Send.Sleep.entry (i.val+1) WarmCore.Cube16B8.data a.1 a.2 k * Send.Sleep.adjust a.1 a.2.1 k) *
    foldedWeight T d a.1.1 a.1.2.1 a.1.2.2.1 a.2.2.1 k

theorem sparseMass (T : Frames i) (d : Fin 4) (a : Item) :
    massAt T d a = ∑ k ∈ neededLag (i.val+1) a, lagCost T d a k := by
  unfold massAt
  rw [foldedBasis]
  symm
  unfold neededLag lagCost
  apply sum_subset (filter_subset _ _)
  intro k hk hn
  simp only [mem_filter,hk,true_and] at hn
  by_cases h : allowedLag (i.val+1) 26 a.1.1 a.1.2.1 a.2.2.1 k
  · have hs : a.1.1-k.2.1 < a.2.1 := by
      have hv := h.1
      have ht : ¬ a.2.1+k.2.1 ≤ a.1.1 := fun he => hn ⟨h,he⟩
      omega
    simp only [Send.Sleep.adjust,Nat.descFactorial_eq_zero_iff_lt.mpr hs,Nat.cast_zero,mul_zero,zero_mul]
  apply mul_eq_zero_of_right
  unfold foldedWeight
  apply sum_eq_zero
  intro s hs
  exact mul_eq_zero_of_right _ (singletonZero (x:=(a.1.1,a.1.2.1,a.1.2.2.1,a.1.2.2.1))
    ((memUniverse s _).mp (mem_filter.mp hs).1) _ h)

#print axioms sparseMass
end Forward.RoundedRates.Direct.Inverse.Frames
namespace Forward.RoundedRates.Send
namespace Sleep
open Send.Shared
open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic (denominator denominator_pos)
open PhysicalSum.ChainRim.Temperature (atRates)

def ticketAt (k : LagKey) : Ticket := ⟨0,k.2.1,k.2.2.1,k.2.2.2,0,0,0,0⟩

def thermal (q count : ℕ) (j : Shared.Index) (k : LagKey) (c : ℕ) :=
  rounded q (q-(count+k.2.2.1)-k.1-j.2.1) (count-k.2.1-j.1+k.1)
    (k.2.1+k.2.2.1-c) c j.2.2

def numeratorAt (q : ℕ) (B : WarmCore.Cube) (x : Shared.Label) (j : Shared.Index) (k : LagKey) :=
  (x.1-k.2.1).descFactorial j.1 *
    ∑ c ∈ range 7, paidNat (ticketAt k) B x.2.2.2 c * thermal q x.1 j k c

def denominatorAt (q : ℕ) := ((2^500:ℕ):ℚ) * denom q 0 0

theorem denominatorAtPos (q : ℕ) : 0 < denominatorAt q := by
  have hn := denominator_pos 0
  unfold denominatorAt denom
  positivity

theorem thermalEq {q count lim : ℕ} {j : Shared.Index} {k : LagKey}
    (h : allowedLag q 26 count lim j.2.1 k) (c : ℕ) :
    ageRate (q-(count+k.2.2.1)) (count-k.2.1) (k.2.1+k.2.2.1) k.1 j.1 j.2.1 j.2.2 c =
      (thermal q count j k c:ℚ)/denom q 0 0 := by
  unfold ageRate thermal
  apply roundedEq
  obtain ⟨h₁,h₂,_⟩ := h
  omega

theorem numeratorEq {q : ℕ} (B : WarmCore.Cube) (x : Shared.Label) (j : Shared.Index) (k : LagKey)
    (h : allowedLag q 26 x.1 x.2.1 j.2.1 k) :
    entry q B x j k * adjust x j.1 k =
      (numeratorAt q B x j k:ℚ) / denominatorAt q := by
  have he (c : ℕ) :
      (∑ t ∈ (range (k.2.1+k.2.2.1+1)).filter (fun t => min 6 t = c),
        Send.endPrice B x.2.2.2 k.2.1 k.2.2.1 k.2.2.2 t) =
      (paidNat (ticketAt k) B x.2.2.2 c:ℚ) / ((2^500:ℕ):ℚ) := paidEq (ticketAt k) B x.2.2.2 c
  simp only [entry,lagMat,he,thermalEq (j:=j) h,numeratorAt,adjust,denominatorAt,
    Nat.cast_mul,Nat.cast_sum,mul_sum,sum_mul,sum_div]
  apply sum_congr rfl
  intro _ _
  ring

#print axioms numeratorEq

end Sleep
end Forward.RoundedRates.Send
namespace Forward.RoundedRates.Direct.Inverse.Frames
open Send.Sleep
variable {i : Fin 28}

def rateAt (q : ℕ) (a : Item) (k : LagKey) :=
  (numeratorAt q WarmCore.Cube16B8.data a.1 a.2 k:ℚ)/denominatorAt q

abbrev Weights := ℕ → ℕ → Mask → ℕ → LagKey → ℚ

def computedMass (q : ℕ) (W : Weights) (a : Item) :=
  ∑ k ∈ neededLag q a, rateAt q a k * W a.1.1 a.1.2.1 a.1.2.2.1 a.2.2.1 k

theorem computedBound (T : Frames i) (d : Fin 4) (W : Weights) (a : Item)
    (hw : ∀ k ∈ neededLag (i.val+1) a,
      foldedWeight T d a.1.1 a.1.2.1 a.1.2.2.1 a.2.2.1 k ≤
        W a.1.1 a.1.2.1 a.1.2.2.1 a.2.2.1 k) :
    massAt T d a ≤ computedMass (i.val+1) W a := by
  rw [sparseMass]
  apply sum_le_sum
  intro k hk
  unfold lagCost rateAt
  rw [numeratorEq _ _ _ _ (mem_filter.mp hk).2.1]
  exact mul_le_mul_of_nonneg_left (hw k hk) (div_nonneg (Nat.cast_nonneg _) (denominatorAtPos _).le)

#print axioms computedBound
