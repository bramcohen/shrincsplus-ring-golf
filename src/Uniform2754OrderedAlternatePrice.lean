import Uniform2754OrderedSwitchPrice
import Uniform2754OrderedEarlyPrice
import Uniform2754OrderedRaiseFee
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


theorem alternatePrice (e : Option (Fin n) ≃ Fin (n+1))
    (U : Fin n → Finset (Core k)) (one : (Fintype.piFinset (tickets U)).Nonempty)
    (i : Fin n) (free : Exposed k (p.val+1+g) (onCore k (U i)))
    (stop : pattern p.val d (len g d) x)
    (before : lag ≤ d) (lt : d≤g)
    (lo : 26 ≤ p.val) (hi : p.val+1≤32) (short : lag≤3) (small : g≤8)
    (time : 4*B=p.val+1+lag)
    (accept : Option (Fin n) → Bool → Prop) (ρ : Option (Fin n) → Lane → ℚ)
    (hot : accept none true)
    (cold : accept (some i) = fun b => b=false)
    (fee : ρ (some i) = laneFee p.val (4*B) (g+1) 10)
    (closed : Closed (routeOf k) (U i) (p.val+1+g))
    (edge : ∀ y∈U i,markAt (routeOf k y) (Event.path k x) p.val g (size g))
    (helpers : ∀ j,j≠i → Grouped (Event.path k x) (4*B) (g-lag) (d-lag)
      (Event.path k) (tickets U j) (accept (some j)) (ρ (some j))) :
    ∃ S,FlagDeparture 0 (4*B) (g-lag) (d-lag) (selectedFlags (accept ∘ e.symm))
      (e none) (ρ ∘ e.symm) (_root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.alternate p B U i g d x) (tapeOf (Event.path k x)) S := by
  unfold _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.alternate
  split
  next h =>
    unfold cutDepth at h
    exact switchPrice e U one i free stop before lt (by omega) lo hi short small time
      accept ρ hot cold fee helpers
  next h =>
    unfold cutDepth at h
    refine earlyPrice e U one stop before (by omega) (by omega) time accept ρ hot ?_
    intro j
    by_cases eq : j=i
    · subst j
      rw [cold,fee]
      refine groupedMarker closed (by omega) (by omega) ?_
      intro T y sub full fixed
      obtain ⟨u,hu⟩ := full
      have a := fixed.near (s:=4*B) (d:=d-lag) (G:=g-lag) lo hi (by omega) (by omega)
        small (show d<g by omega) (patternLeaves stop (by omega)) (by omega)
        (by omega) (by omega) hu (edge u (sub hu))
      exact a.raise (laneFee_mono (by omega))
    exact helpers j eq
#print axioms alternatePrice
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
