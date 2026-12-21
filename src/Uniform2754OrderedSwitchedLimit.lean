import Uniform2754OrderedPatchedApply
import Uniform2754OrderedPatchedRetire
import Uniform2754OrderedStoppedBill
import Uniform2754OrderedAlternatePrice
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




theorem switchedLimit (p : Fin 44) (U : Fin n → Finset (Core k)) (a : Fin n)
    (z : Core k) (ranks : Ranks (Fin n)) (x : Ticket) (top : p.val+1+g ≤ 44)
    (early : ℕ → ℚ) (R : ℚ)
    (bound : ∀ X : ℕ → Ticket,
      (∀ d ≤ g,pattern p.val d (len g d) (X d)) →
      (∀ d ≤ g,Paired.Forest.Prefix (p.val+1) (routeOf k z) (Event.path k (X d))) →
      (∀ d < min g lag,_root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.alternate p B U a g d (X d) ≤ early d) ∧
      (lag ≤ g → stoppedBill
        (fun d => _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.alternate p B U a g (lag+d) (X (lag+d))) (g-lag) ≤ R) ∧
      (g < lag → _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.alternate p B U a g g (X g) ≤ R)) :
    switched p B z ranks x U a g ≤ prefixBill early (min g lag) + R / 2^min g lag := by
  unfold switched
  refine le_trans (avgMono ?_) (le_of_eq (avgConst _))
  intro y
  let b := Stopping.Patched.target p.val B z ranks.2 x y
  let X := fun d => Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.force p.val d (len g d) b
  have patternX (d) (_ : d ≤ g) : pattern p.val d (len g d) (X d) :=
    Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.forced _ _ _ _ (by unfold len;omega)
  obtain ⟨before,after,last⟩ := bound X patternX
    (fun d _ => forcePrefix p.val B ranks.2 z x y d (len g d) (by unfold len;omega))
  exact stoppedQuote (g:=g) (lag:=lag)
    (fun d => _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.alternate p B U a g d (X d)) early R before after last
#print axioms switchedLimit
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
