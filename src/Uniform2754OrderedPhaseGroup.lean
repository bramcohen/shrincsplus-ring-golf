import Uniform2754OrderedExactPhase
import Uniform2754OrderedPrefixHelpers
import Uniform2754OrderedPortionSupply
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
    {R : Ranks (Fin n)} {M : Policies}
    {b : Bonus n}

namespace Offers
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Paired.Forest

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival
variable {A : Finset (Core k)} {j i : ℕ}

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Reentry.Uniform2754.HighSource
variable {p : Fin 44} {x : Ticket} {d : ℕ} {H : Ticket → Prop}



open _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional
open Continuing (tickets)






theorem phaseOne (e : Slice k A w j P .centered) (one : A.Nonempty)
    (short : lag ≤ 3) (hi : j+1+lag ≤ 32) (le : i ≤ lag) :
    (phase k A w (j+1) lag i).Nonempty := by
  have pos : (0:ℚ) < (phase k A w (j+1) lag i).card := by
    rw [exactPhase e short hi le]
    exact mul_pos (Nat.cast_pos.mpr (card_pos.mpr one)) (by positivity)
  exact card_pos.mp (Nat.cast_pos.mp pos)

theorem phaseGroup {G : ℕ} (e : Slice k A w j P .centered) (one : A.Nonempty)
    (short : lag ≤ 3) (hi : j+1+lag ≤ 32) (le : i ≤ lag) :
    Grouped w (j+1+lag) G d (Event.path k) (population k (phase k A w (j+1) lag i))
      (portionAccept lag i) (portionFee lag i) := by
  rcases lt_or_eq_of_le le with lt|rfl
  · rw [portionAccept,portionFee,if_neg lt.ne,if_neg lt.ne]
    exact ((provideLeft e lt short hi (phaseOne e one short hi le)).tickets (by omega)).grouped
  rw [portionAccept,portionFee,if_pos rfl,if_pos rfl]
  exact ((provideStayed e hi (fun _ => 1) le_rfl).tickets (by omega)).grouped

theorem phaseTicketCount (e : Slice k A w j P .centered)
    (short : lag ≤ 3) (hi : j+1+lag ≤ 32) (le : i ≤ lag) :
    ((population k (phase k A w (j+1) lag i)).card:ℚ) =
      (population k A).card * (1/(2:ℚ)^depth lag i) := by
  rw [populationCount,populationCount,Nat.cast_mul,Nat.cast_mul,
    exactPhase e short hi le,mul_right_comm]
#print axioms phaseGroup
#print axioms phaseTicketCount
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
