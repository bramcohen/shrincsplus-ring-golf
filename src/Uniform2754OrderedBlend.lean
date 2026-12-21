import Uniform2754OrderedRateBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies}
    {x : Fin n → Seed} {b : Bonus n}

namespace Offers
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Paired.Forest

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival
variable {A : Finset (Core k)} {j i : ℕ}

variable {G d : ℕ}




open Reentry.Uniform2754.HighSource.Rolling


open Colors CarrierPaid CarrierRolled CarrierAccept

namespace CensusSum
variable (D : Fin n → Choice) (k : ℕ)
open _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional

theorem blend (P Q : (Fin n → ℕ) → ℚ) :
    familyCost D (fun r => prefixBill (fun _ => P r) k + Q r / 2^k) =
    prefixBill (fun _ => familyCost D P) k + familyCost D Q / 2^k := by
  simp only [familyCost,prefixBill,mul_add,sum_add_distrib,mul_sum,←mul_div_assoc,sum_div]
  congr 1
  exact sum_comm

theorem portions (P : (Fin n → ℕ) → ℕ → ℚ) :
    familyCost D (fun r => portionTotal k (P r)) =
      portionTotal k (fun b => familyCost D (fun r => P r b)) := by
  simp only [familyCost,portionTotal,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro r _
  exact mul_left_comm _ _ _

#print axioms blend
#print axioms portions
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
