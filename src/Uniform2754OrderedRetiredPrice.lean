import Uniform2754OrderedPlainGroup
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



theorem retiredGroup (stop : pattern p.val d (len g d) x)
    (gone : p.val+1+d < s) (lt : d<g)
    (lo : 26 ≤ p.val) (hi : p.val+1≤32) (short : s ≤ p.val+1+3) (small : g≤8)
    (closed : Closed (routeOf k) A (p.val+1+g))
    (edge : ∀ y∈A,markAt (routeOf k y) (Event.path k x) p.val g (size g)) :
    PlainGroup (Event.path k x) s (Event.path k) (population k A)
      (fun b => b=false) (laneFee p.val s g 10) := by
  let key := fun y => markerKey (Event.path k x) p.val g (routeOf k y)
  refine ⟨fun y => key (Reentry.draw k y).1,fun z => ?_⟩
  rw [filteredPopulation]
  rintro ⟨y,hy⟩
  have mem := inPopulation.mp hy
  have fixed := markerFixed (w:=Event.path k x) closed (by omega) z
  exact (fixed.retired lo hi (by omega) short small lt (patternLeaves stop lt) gone
    mem (edge _ (mem_filter.mp mem).1)).tickets (by omega)

theorem retiredPrice (U : Fin n → Finset (Core k)) (one : (Fintype.piFinset (tickets U)).Nonempty)
    (i : Fin n) (stop : pattern p.val d (len g d) x)
    (gone : p.val+1+d < 4*B) (lt : d<g)
    (lo : 26 ≤ p.val) (hi : p.val+1≤32) (short : 4*B ≤ p.val+1+3) (small : g≤8)
    (accept : Fin n → Bool → Prop) (ρ : Fin n → Lane → ℚ)
    (cold : accept i = fun b => b=false)
    (fee : ρ i = laneFee p.val (4*B) g 10)
    (closed : Closed (routeOf k) (U i) (p.val+1+g))
    (edge : ∀ y∈U i,markAt (routeOf k y) (Event.path k x) p.val g (size g))
    (helpers : ∀ j,j≠i → Grouped (Event.path k x) (4*B) 0 0
      (Event.path k) (tickets U j) (accept j) (ρ j)) :
    PlainCertificate (Event.path k x) (4*B) accept ρ
      (_root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.alternate p B U i g d x) := by
  rw [_root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.alternate,if_neg (by unfold cutDepth;omega)]
  refine plainGrouped (Equiv.refl _) (by omega) (fun _ => Event.path k) _ one accept ρ ?_
  intro j
  by_cases eq : j=i
  · subst j
    rw [cold,fee]
    exact retiredGroup stop gone lt lo hi short small closed edge
  exact (helpers j eq).plain
#print axioms retiredPrice
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
