import Uniform2754ChainWarmProofTraceLagHornerSignal
import Uniform2754ChainWarmProofTraceLagHornerSections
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

namespace Forward.RoundedRates.Direct.Inverse.Frames
open Send.Sleep
open WarmCore.Intake (Occupancy)
open WarmCore.Intake.Light
open Send.Sleep
variable {i : Fin 28}



def signal (q k j b : ℕ) (x : Send.Shared.Index) (c l : ℕ) :=
  if k+b+x.2.1+l ≤ q then thermal q k x (l,j,b,0) c else 0

def factorAt (a : Item) (t : SectionKey) (c : ℕ) :=
  (a.1.1-t.1).descFactorial a.2.1 *
    paidNat (ticketAt (0,t)) WarmCore.Cube16B8.data a.1.2.2.2 c

theorem separate (q : ℕ) (a : Item) (t : SectionKey) :
    tariff q a t = fun l => ∑ c ∈ range 7,
      factorAt a t c * signal q a.1.1 t.1 t.2.1 a.2 c l := by
  funext l
  simp only [tariff,numeratorAt,factorAt,signal,mul_sum,mul_assoc]
  split
  · rfl
  · simp

def thermalBill (q k j b : ℕ) (x : Send.Shared.Index) (c A B : ℕ) :=
  let f := signal q k j b x c
  A * Lag.Horner.anchor f (q-(k+b)) + (B-A)*Lag.Horner.rise f (q-(k+b))

theorem adjustPair (A B m z : ℕ) (hm : m ≤ z) :
    A*(z-m)+B*m ≤ A*z+(B-A)*m := by
  have hz := Nat.mul_le_mul_left m (show B ≤ A+(B-A) by omega)
  rw [mul_comm m, mul_comm m,add_mul] at hz
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left A hm
  omega

theorem thermalBound (q cap : ℕ) (Z₁ Z₂ : Lag.Horner.Schedule) (a : Item) (t : SectionKey) :
    normalPart q cap Z₁ Z₂ a t ≤
      ∑ c ∈ range 7, factorAt a t c * thermalBill q a.1.1 t.1 t.2.1 a.2 c
        (sectionProjection q cap a t Z₁) (sectionProjection q cap a t Z₂) := by
  unfold normalPart
  dsimp only
  apply le_trans (adjustPair _ _ _ _ (le_max_right _ _))
  rw [separate]
  apply le_trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Lag.Horner.anchorWeighted _ _ _ _))
    (Nat.mul_le_mul_left _ (Lag.Horner.riseWeighted _ _ _ _)))
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro c _
  unfold thermalBill domain
  dsimp only
  exact le_of_eq (by ring)

#print axioms thermalBound

def packCost (q cap : ℕ) (Z₁ Z₂ : Lag.Horner.Schedule) (a : Item) (j b c : ℕ) :=
  let first := fun h => sectionProjection q cap a (j,b,h) Z₁
  let second := fun h => sectionProjection q cap a (j,b,h) Z₂
  let collect := fun (f : ℕ → ℕ) =>
    ∑ h ∈ range (b+1),paidNat (ticketAt (0,j,b,h)) WarmCore.Cube16B8.data a.1.2.2.2 c * f h
  let g := signal q a.1.1 j b a.2 c
  collect first * Lag.Horner.anchor g (q-(a.1.1+b)) +
  collect (fun h => second h-first h) * Lag.Horner.rise g (q-(a.1.1+b))

theorem packBound (q cap : ℕ) (Z₁ Z₂ : Lag.Horner.Schedule) (a : Item) (j b : ℕ) :
    (∑ h ∈ range (b+1),normalPart q cap Z₁ Z₂ a (j,b,h)) ≤
      (a.1.1-j).descFactorial a.2.1 * ∑ c ∈ range 7,packCost q cap Z₁ Z₂ a j b c := by
  apply le_trans (sum_le_sum (fun h _ => thermalBound q cap Z₁ Z₂ a (j,b,h)))
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro c _
  simp only [packCost,sum_mul,←sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro h _
  simp only [factorAt,thermalBill]
  exact le_of_eq (by ring)

def hotPrice (T : Frames i) (B : WidthBasis i) (cap : ℕ)
    (Z : Lag.Horner.Schedule) (a : Item) (j : ℕ) :=
  if a.1.1 ≤ cap then Lag.Horner.applyPrices (i.val+1) cap a.1.1 0 0 0 (sectionPrice a (j,0,0)) Z
  else flatPrice (i.val+1) a.1.1 (sectionPrice a (j,0,0)) (unified T B)

def hotWeight (q : ℕ) (a : Item) (j b : ℕ) :=
  Lag.Horner.Choice.Pool.payout (q-a.1.1) 2 b *
    ∑ c ∈ range 7, (∑ h ∈ range (b+1),paidNat (ticketAt (0,j,b,h))
      WarmCore.Cube16B8.data a.1.2.2.2 c) * hot q a.2 c

theorem hotEq (T : Frames i) (B : WidthBasis i) (cap : ℕ)
    (Z : Lag.Horner.Schedule) (a : Item) (j b : ℕ) :
    (∑ h ∈ range (b+1),coarsePart T B cap Z a (j,b,h)) =
      (a.1.1-j).descFactorial a.2.1 * hotPrice T B cap Z a j *
      Lag.Horner.Choice.Pool.payout (i.val+1-a.1.1) 3 a.2.2.1 * hotWeight (i.val+1) a j b := by
  simp only [coarsePart,poolQuote,broad,hotPrice,hotWeight,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro h _
  rw [show sectionPrice a (j,b,h) = sectionPrice a (j,0,0) by rfl]
  ring

#print axioms packBound
#print axioms hotEq

def combinedPart (T : Frames i) (B : WidthBasis i) (cap : ℕ)
    (Z₁ Z₂ : Lag.Horner.Schedule) (a : Item) (j b : ℕ) :=
  let q := i.val+1
  if Send.Sleep.capAt q (j+b)=a.1.2.1 then
    if a.1.1+b ≤ cap then
      if a.1.1+b+a.2.2.1≤q then
        (a.1.1-j).descFactorial a.2.1 * ∑ c ∈ range 7,packCost q cap Z₁ Z₂ a j b c
      else 0
    else
      (a.1.1-j).descFactorial a.2.1 * hotPrice T B cap Z₁ a j *
      Lag.Horner.Choice.Pool.payout (q-a.1.1) 3 a.2.2.1 * hotWeight q a j b
  else 0

def totalFast (T : Frames i) (B : WidthBasis i) (cap : ℕ)
    (Z₁ Z₂ : Lag.Horner.Schedule) (a : Item) :=
  ∑ j ∈ range (a.1.1-a.2.1+1),
    ∑ b ∈ range (min 26 (i.val+1-a.1.1+1)),combinedPart T B cap Z₁ Z₂ a j b

theorem totalFastBound (T : Frames i) (B : WidthBasis i) (cap : ℕ)
    (Z₁ Z₂ : Lag.Horner.Schedule) (a : Item) :
    rowTotal T B cap Z₁ Z₂ a ≤ totalFast T B cap Z₁ Z₂ a := by
  apply le_trans (widen (i.val+1) cap a (normalPart (i.val+1) cap Z₁ Z₂ a)
    (coarsePart T B cap Z₁ a))
  apply sum_le_sum
  intro j _
  apply sum_le_sum
  intro b _
  unfold combinedPart
  dsimp only
  by_cases hv : Send.Sleep.capAt (i.val+1) (j+b)=a.1.2.1
  · simp only [hv,if_true]
    by_cases hc : a.1.1+b ≤ cap
    · simp only [hc,if_true]
      by_cases hp : a.1.1+b+a.2.2.1≤ i.val+1
      · simp only [hp,if_true]
        exact packBound _ _ _ _ _ _ _
      · simp [hp]
    · simp only [if_neg hc]
      exact (hotEq ..).le
  · simp [hv]

#print axioms totalFastBound
