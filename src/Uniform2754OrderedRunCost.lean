import Uniform2754OrderedCombined
import Uniform2754OrderedBlend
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
open _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional

variable (D : Fin n → Choice) (a : Fin n) (j g lag : ℕ)
    (A : Book n s) (C : Book (n+1) s)

def carrierRun (test : Bool → Prop) (fee : Lane → ℚ) :=
  run n (combined D a j s (g+1)) (advance (select test fee) (costTable C))

def remainder :=
  if lag ≤ g then carrierRun D a j g C (fun b => b=true) (fun _ => 1) else
    portionTotal (lag-g) (fun b =>
      carrierRun D a j g C (portionAccept (lag-g) b) (portionFee (lag-g) b))

theorem after :
    familyCost D (fun r => (fees D r).afterCost C (front n) a j g lag) =
      remainder D a j g lag C := by
  by_cases h : lag ≤ g
  · simp only [Terms.afterCost,remainder,if_pos h,Terms.active]
    exact withExtra _ _ _ _ _ _ _ _
  simp only [Terms.afterCost,remainder,if_neg h,Terms.finished]
  rw [portions]
  unfold portionTotal
  apply sum_congr rfl
  intro b _
  exact congrArg (fun x : ℚ => 1 / 2 ^ depth (lag-g) b * x)
    (withExtra D a j s g C (portionAccept (lag-g) b) (portionFee (lag-g) b))

def total :=
  prefixBill (fun _ => run n (combined D a j s g) (costTable A)) (min g lag) +
    remainder D a j g lag C / 2^min g lag

theorem cost :
    familyCost D (fun r => (fees D r).price A C (front n) a j g lag) =
      total D a j g lag A C := by
  unfold Terms.price total
  rw [blend,after,initial]

theorem fitsTotal {shape : List Tile} (f : Fin shape.length ↪ Fin n) (last : Fin shape.length)
    (st : Fin n → Status) (M : Book n (j+1+lag)) (N : Book (n+1) (j+1+lag))
    (h4 : (j+1+lag)%4=0) (hs : j+1+lag<36) {cap : ℚ}
    (bound : total (assigned f st j lag) (f last) j (shape.get last).1 lag M N ≤ cap) :
    assignmentFits f last st j lag cap := by
  apply fitsCost f last st j lag M N (front n) h4 hs
  exact (cost _ _ _ _ _ _ _).le.trans bound
#print axioms fitsTotal
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
