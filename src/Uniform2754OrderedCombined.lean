import Uniform2754OrderedChoiceAverage
import Uniform2754OrderedFront
import Uniform2754OrderedAssignmentCost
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

variable (D : Fin n → Choice) (a : Fin n) (j s g : ℕ)

def markedRow (b : Fin n) (r : ℕ) : Lane → ℚ :=
  if b=a then select (fun v => v=false) (laneFee j s g 10)
  else select ((D b).accept r) ((D b).charge r)

def combined := average D (markedRow D a j s g)

theorem markedScreen (r : Fin n → ℕ) :
    let L := (fees D r).retired a j s g
    screen L.accept L.charge = fun b => markedRow D a j s g b (r b) := by
  funext b l
  by_cases h : b=a <;>
    simp only [screen,Terms.retired,Terms.markedFees,fees,markedRow,select,h,↓reduceIte]
  by_cases e : decide (l=Lane.centered) = false <;> simp only [e,↓reduceIte]

theorem initial (A : Book n s) :
    familyCost D (fun r => A.rate ((fees D r).retired a j s g)) =
      run n (combined D a j s g) (costTable A) := by
  simp only [Book.rate,rolledCost,markedScreen]
  exact averageCost _ _ _

theorem withExtra (C : Book (n+1) s) (test : Bool → Prop) (fee : Lane → ℚ) :
    familyCost D (fun r => C.rate ((fees D r).extended a j s g test fee (front n))) =
      run n (combined D a j s (g+1)) (advance (select test fee) (costTable C)) := by
  simp only [extra,markedScreen]
  exact averageCost _ _ _

#print axioms initial
#print axioms withExtra
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
