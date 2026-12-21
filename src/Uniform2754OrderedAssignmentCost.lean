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

variable {shape : List Tile} (f : Fin shape.length ↪ Fin n) (last : Fin shape.length)
    (st : Fin n → Status) (j lag : ℕ) (A : Book n (j+1+lag)) (C : Book (n+1) (j+1+lag))
    (e : Option (Fin n) ≃ Fin (n+1))

def assignmentCost :=
  let D := assigned f st j lag
  familyCost D fun r => (fees D r).price A C e (f last) j (shape.get last).1 lag

theorem fitsCost (h4 : (j+1+lag)%4=0) (hs : j+1+lag<36) {cap : ℚ}
    (bound : assignmentCost f last st j lag A C e ≤ cap) :
    assignmentFits f last st j lag cap :=
  ⟨e,_,fun r _ => Terms.fitsPrice _ A C e (f last) j (shape.get last).1 lag
    (Terms.assignedGood f st j lag r) h4 hs,bound⟩
#print axioms fitsCost
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
