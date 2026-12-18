import Uniform2754ChainWarmProofLoop
import Uniform2754ChainBinsPolynomial
import Uniform2754ChainRimWarmShared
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

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward
open _root_.Uniform2754.Small.Packed (limb polynomial_limb)

def young (s : Marked) : Marked := { s with base := {s.base with three := 0}, three := 0 }

def ageWord (R a b q : ℕ) (s : Marked) :=
  a^s.base.three * ((1+4*R)^s.three *
    ((1+2*R)^(s.base.three-s.three) * (a+b*R)^(q-s.base.size)))

def ageTotal (R a b q : ℕ) (I : Finset Marked) (w : Marked → ℕ) :=
  ∑ s ∈ I,w s * ageWord R a b q s

theorem ageDigit {R a b q : ℕ} {I : Finset Marked} {w : Marked → ℕ}
    (fit : ageTotal 1 a b q I w < R)
    (hab : a+b ≤ 4096) (hq : q ≤ 28) (hs : ∀ s ∈ I,Sound s q) (j : ℕ) :
    limb R (ageTotal R a b q I w) j = ∑ s ∈ I, w s * (a^s.base.three *
       coeff a b s.three s.base.three (q-s.base.size) j) := by
  let P : ℕ[X] := ∑ s ∈ I,C (w s)* (C (a^s.base.three) *
    series a b s.three s.base.three (q-s.base.size))
  have E : ∀ x,P.eval x = ageTotal x a b q I w := by
    intro x
    simp only [P,ageTotal,ageWord,eval_finsetSum,eval_mul,eval_C,series,
      eval_pow,eval_add,eval_X]
  rw [←E] at fit ⊢
  rw [polynomial_limb _ _ fit]
  unfold P
  rw [finsetSum_coeff]
  apply sum_congr rfl
  intro s h
  have t := hs s h
  simp only [Sound,Counts.size] at t
  rw [coeff_C_mul,coeff_C_mul,coeffEq _ _ _ _ _ _ hab (by omega) (by omega) (by omega)]

theorem ageSum {R a b q : ℕ} {I : Finset Marked} {w : Marked → ℕ}
    (fit : ageTotal 1 a b q I w < R)
    (ha : 0 < a) (hab : a+b ≤ 4096) (hq : q ≤ 28) (hs : ∀ s ∈ I,Sound s q)
    (r d : ℕ) (eq : ∀ s ∈ I,s.base.three+(q-s.base.size)=r) (F : ℕ → ℚ) :
    readBatch R (r+1) (ageTotal R a b q I w) (d*a^r) F =
    ∑ s ∈ I,(w s:ℚ)/d * old a b s.three s.base.three (q-s.base.size) F := by
  unfold readBatch
  simp only [ageDigit fit hab hq hs,Nat.cast_mul,Nat.cast_pow,Nat.cast_sum,sum_mul,Finset.sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro s h
  rw [←eq s h]
  simp only [old,Finset.sum_div,mul_sum,pow_add]
  apply sum_congr rfl
  intro j _
  have ne : (a:ℚ) ≠ 0 := by positivity
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

#print axioms ageSum

theorem dualSwitch (I : Finset Marked) (w : Marked → ℚ) (n p : ℕ)
    (g : Marked → ℕ → ℕ → ℚ) :
    dualScan n p (fun i h => ∑ s ∈ I,w s*g s i h) =
    ∑ s ∈ I,w s * dualScan n p (g s) := by
  simp only [dualScan,scan,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro s _
  ring

def rowMass (I : Finset Marked) (w : Marked → ℕ) (d : ℕ) : SumAt Row :=
  fun f => ∑ x ∈ I, (w x:ℚ)/d * f (.inl x)

def sendAge (R a d data q k : ℕ) (y : Marked) : SumAt Slot := fun g =>
  let r := q - y.base.size
  dualScan y.base.two y.two fun i h =>
    readBatch R (r+1) data (d*a^r) fun m =>
      if i+m<k then g (.inl (compress y (i+m) i h)) else 0

theorem arriveGrouped {R u q : ℕ} {I : Finset Marked} {w : Marked → ℕ}
    (p k d : ℕ) (y : Marked)
    (fit : ageTotal 1 (denom u (index p)) (numer u (index p)) q I w < R)
    (hu : Width u) (hq : q ≤ 28) (hs : ∀ s ∈ I,Sound s q)
    (eq : ∀ s ∈ I,young s = y) :
    arrive u k q p (rowMass I w d) =
    sendAge R (denom u (index p)) d
      (ageTotal R (denom u (index p)) (numer u (index p)) q I w) q k y := by
  obtain ⟨ha,hab,_⟩ := measured hu (index p)
  have e : ∀ s ∈ I,s.base.three+(q-s.base.size)=q-y.base.size := by
    intro s h
    have t := (hs s h).1
    rw [←eq s h]
    simp only [Counts.size,young] at t ⊢
    omega
  funext g
  simp only [sendAge,ageSum fit ha hab hq hs _ _ e,dualSwitch]
  unfold arrive rowMass
  apply sum_congr rfl
  intro s h
  rw [←eq s h]
  exact congrArg (fun z : ℚ => (w s:ℚ)/d*z) (arrivalWordEq hu hq k p (hs s h) (fun x => g (.inl x))).symm

#print axioms arriveGrouped
