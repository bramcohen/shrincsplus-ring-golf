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
open _root_.Uniform2754.Small.Packed (limb polynomial_limb)
def indices (e : Ticket) (q : ℕ) :=
  range (q-(e.count+e.arrivals)+1) ×ˢ range (q+1)

def slot (q : ℕ) (a : ℕ × ℕ) := (q+1)*a.1 + a.2

def key (q : ℕ) := (q+1)*q + q

def tagged (e : Ticket) (q : ℕ) (B : WarmCore.Cube) (v : Mask) (s : ℕ) (a : ℕ × ℕ) :=
  totalNat e q B v s a.1 a.2 * 2048^(q-a.1)

def word (e : Ticket) (q : ℕ) (d : Fin 4) (B : WarmCore.Cube) (m v : Mask) (s b : ℕ) :=
  Dot.weightWord (indices e q) (key q) (slot q) (tagged e q B v s) b *
    Ticket.totalWord q d e.count (e.cell q d 0).limit m v s b

theorem read (e : Ticket) (q : ℕ) (d : Fin 4) (B : WarmCore.Cube) (m v : Mask) (s b : ℕ)
    (fit : word e q d B m v s 1 < b) :
    limb b (word e q d B m v s b) (key q) =
      ∑ a ∈ indices e q, tagged e q B v s a *
        (Ticket.totalPoly q d e.count (e.cell q d 0).limit m v s).coeff (slot q a) := by
  have ok : ∀ a ∈ indices e q, slot q a ≤ key q := by
    intro a ha
    simp only [indices,mem_product,mem_range] at ha
    exact Nat.add_le_add (Nat.mul_le_mul_left (q+1) (by omega : a.1 ≤ q)) (by omega)
  unfold word at fit ⊢
  rw [←Dot.weightsEq,←Ticket.wordEq,←eval_mul] at fit ⊢
  rw [polynomial_limb _ _ fit,Dot.extract _ _ _ _ ok]

theorem priceEq (q : ℕ) (d : Fin 4) (count lim : ℕ) (m v : Mask) (s p y : ℕ)
    (hs : p+s ≤ q) (hy : y ≤ q) :
    Ticket.cost q d count lim m v s p y =
      ((Ticket.totalPoly q d count lim m v s).coeff ((q+1)*p+y):ℚ) /
        (Ticket.norm q 0 * Ticket.norm q s) := by
  simp only [Ticket.totalPoly,finsetSum_coeff,Dot.packetEq,sparseEq hs hy,Nat.cast_sum,
    Finset.sum_div,Ticket.cost,Ticket.term]

theorem scaling (e : Ticket) (q p : ℕ) (h : p ≤ q) :
    divisor e q q = divisor e q p * (2048:ℚ)^(q-p) := by
  unfold divisor
  rw [show (2048:ℚ)^q = 2048^p * 2048^(q-p) by rw [←pow_add,Nat.add_sub_of_le h]]
  ring

def dot (e : Ticket) (q : ℕ) (d : Fin 4) (B : WarmCore.Cube) (m v : Mask) (s b : ℕ) :=
  (limb b (word e q d B m v s b) (key q):ℚ) /
    ((Ticket.norm q 0 * Ticket.norm q s) * divisor e q q)

theorem dotEq (e : Ticket) (q : ℕ) (d : Fin 4) (B : WarmCore.Cube) (m v : Mask) (s b : ℕ)
    (he : e.count ≤ q) (hs : s ≤ e.count-e.follow)
    (fit : word e q d B m v s 1 < b) :
    (∑ p ∈ range (q-(e.count+e.arrivals)+1), ∑ y ∈ range (q+1),
      Ticket.cost q d e.count (e.cell q d 0).limit m v s p y *
        folded e q (Send.endPrice B) v s p y) = dot e q d B m v s b := by
  rw [dot,read _ _ _ _ _ _ _ _ fit,indices,Finset.sum_product]
  simp only [Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro y hy
  rw [mem_range] at hp hy
  rw [priceEq _ _ _ _ _ _ _ _ _ (by omega) (by omega),totalEq,scaling e q p (by omega)]
  simp only [tagged,slot]
  push_cast
  rw [←mul_assoc _ (divisor e q p)]
  field_simp

#print axioms dotEq
