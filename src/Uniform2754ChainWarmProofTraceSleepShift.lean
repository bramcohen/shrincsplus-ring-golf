import Uniform2754ChainWarmProofTraceSleepColumn
import Uniform2754ChainWarmProofTraceContract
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
open PhysicalSum.ChainRim.Temperature (atRates sleepers)

theorem tierEq (t n k c j : ℕ) :
    Signed.mix (sleepers t n k) (PhysicalSum.ChainRim.price c) j =
      atRates (n-k) (k-min k t) (min k t) c j := by
  unfold atRates sleepers
  rw [show k-min k t + min k t = k by omega,
    show n-k+(k-min k t)+min k t=n-k+k by omega]
  simp [PhysicalSum.ChainRim.Temperature.tiers]

def ageCoeff (L M : List Packet) (p i : ℕ) :=
  if i ≤ p ∧ p-i ≤ size M then coeff L i * coeff M (p-i) else 0

theorem merged (L M : List Packet) (p i : ℕ) (v : ℚ) :
    (coeff L i:ℚ)/2048^i * term M p i v = (ageCoeff L M p i:ℚ) / 2048^p * v := by
  unfold term ageCoeff
  split
  next h =>
    rw [show (2048:ℚ)^p = 2048^i * 2048^(p-i) by rw [←pow_add,Nat.add_sub_of_le h.1]]
    push_cast
    ring
  simp

def delayed (t n H c s p y i : ℕ) :=
  let k := H-i-s
  atRates (n-(p+s)-k) (k-min k t) (min k t) c y

def ages (e : Ticket) (q p i : ℕ) :=
  ageCoeff (recent e.recent e.special)
    (distant (q-(e.count+e.arrivals)) e.recent e.older e.flagged) p i

def constant (e : Ticket) (s p : ℕ) :=
  ((p.factorial*(e.count-e.follow).descFactorial s:ℕ):ℚ)/2048^p

def standby (e : Ticket) (q s p y i c : ℕ) :=
  let N := q-(e.count+e.arrivals)
  let R := e.count-e.follow
  delayed (q-c-(N+R)) (q-c) (q-c-N+e.recent) c s p y i

theorem shifted (e : Ticket) (q : ℕ) (d : Fin 4) (c s p y : ℕ) :
    PhysicalSum.ChainRim.Temperature.cost (e.cell q d c).ctx s p y =
      constant e s p * ∑ i ∈ range (size (recent e.recent e.special)+1),
        (ages e q p i:ℚ) * standby e q s p y i (min 6 c) := by
  unfold PhysicalSum.ChainRim.Temperature.cost
  simp only [Ticket.cell]
  rw [PhysicalSum.ChainRim.Temperature.kernelSix, columnEq]
  unfold column constant
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [merged]
  simp only [mixAt,tierEq,standby,delayed,ages]
  ring

#print axioms shifted
