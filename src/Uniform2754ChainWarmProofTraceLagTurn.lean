import Uniform2754ChainWarmProofTraceLagLate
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

def sendNat (B : WarmCore.Cube) (m : Mask) (l n t j : ℕ) :=
  Narrow.Carry.ceiling B (l+n) n t j (maskSlot m) false +
    Narrow.Carry.ceiling B (l+n) n t j (maskSlot m) true

def sendTerm (q : ℕ) (d : Fin 4) (B : WarmCore.Cube) (s : Marked) (count : ℕ)
    (m : Mask) (p : ℕ) (k : LagKey) (z : Turn) :=
  let n := z.1+z.2.1+(z.2.2.1+z.2.2.2.1)+z.2.2.2.2
  if n < 26 ∧ s.base.lit+n = count then
    sendNat B m s.base.lit n (z.1+z.2.1) k.2.1 *
      lateNumerator q d (emit s z) p k.2.2.1 k.2.2.2 k.1
  else 0

def turnNat (q : ℕ) (d : Fin 4) (B : WarmCore.Cube) (s : Marked)
    (count : ℕ) (m : Mask) (p : ℕ) (k : LagKey) :=
  if m ∈ Bands.first d then
    ∑ z ∈ Send.allowed s (q-s.base.size), edge s (q-s.base.size) z *
      sendTerm q d B s count m p k z
  else 0

def turnRate (p : ℕ) := (p.factorial:ℚ)/2048^p/((2^500:ℕ):ℚ)

theorem turnRateNN (p : ℕ) : 0 ≤ turnRate p := by unfold turnRate; positivity

theorem turnEq (q : ℕ) (d : Fin 4) (B : WarmCore.Cube) (s : Marked)
    (x : Shared.Label) (p : ℕ) (k : LagKey) (hk : allowedLag q 26 x.1 x.2.1 p k) :
    singletonTurn q 26 d (Send.midPrice B) s x p k =
      turnRate p * (turnNat q d B s x.1 x.2.2.1 p k:ℚ) := by
  simp only [singletonTurn,turnNat,hk.1,and_true]
  split
  · rw [Nat.cast_sum,mul_sum]
    apply sum_congr rfl
    intro z _
    simp only [Nat.cast_mul,shift,sendTerm]
    split
    next h =>
      have hc : (emit s z).base.lit = x.1 := h.2
      have hlate := lateEq (p:=p) d (emit s z) x k hc hk
      unfold emit at hlate
      rw [hlate]
      simp only [Send.midPrice,sendNat,turnRate,Nat.cast_mul,Nat.cast_add,emit]
      ring
    simp
  simp

#print axioms turnEq
