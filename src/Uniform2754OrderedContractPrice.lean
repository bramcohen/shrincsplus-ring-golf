import Uniform2754OrderedContractCompare
import Uniform2754OrderedContractAggregate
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

attribute [local instance] laneFinite
namespace Contract

open _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional

theorem bank_pos (j lag : ℕ) (A : Book n (j+1+lag)) (C : Book (n+1) (j+1+lag))
    (h m : ℕ) : 0 ≤ bank j lag A C h m := by
  refine sum_nonneg fun shape _ => ?_
  unfold bankEntry
  split
  · exact tile_pos _ j lag _ A C
  exact le_rfl

def foldedQuote (m : ℕ) (R : Fin n → ℚ × Op) (T : Table) :=
  (m.factorial:ℚ) * (((List.finRange n).map R).foldr includeSlot emptySlots m) T ⟨0,0,0,0,0⟩

theorem assignment (p : Fin 44) (B : ℕ) (m : Fin 9) (V : (Fin n → Status) → ℚ)
    (lag : ℕ) (eq : lag = 4*B-(p.val+1))
    (h4 : (p.val+1+lag)%4=0) (hs : p.val+1+lag<36)
    (A : Book n (p.val+1+lag)) (C : Book (n+1) (p.val+1+lag))
    (T : Table)
    (bankLe : bank p.val lag A C
      (Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.span p.val)
      (m.val+3) ≤ T)
    (bound : ∀ st, validStatus st p.val → ∃ R : Fin n → ℚ × Op,
      (∀ i, SlotBelow (slotPair p.val lag (m.val+3) (st i)) (R i)) ∧
      foldedQuote (m.val+3) R T ≤ V st) :
    assignmentBudget n p B m V := by
  apply budget p B m V lag eq h4 hs A C
  intro st ok
  obtain ⟨R,le,top⟩ := bound st ok
  rw [aggregate st p.val lag A C _ _ (by omega),slot_fold]
  refine le_trans ?_ top
  exact mul_le_mul_of_nonneg_left
    ((below_fold _ R le (List.finRange n) (m.val+3) _ T
      (bank_pos p.val lag A C _ _) bankLe).2 _) (by positivity)

#print axioms assignment
end Contract
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
