import Uniform2754OrderedTicketSupply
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

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered (batchOf takeTicket)


abbrev Label := Site × (ℕ → Bool)

def markerKey (w : Contacts.Path) (i j : ℕ) (u : Contacts.Path) : Label :=
  (AnyCut.normal (w.site 0) 0 (i+1) (u.site (i+1)),
   fun b => if b<j then u.dir (i+1+b) else false)

theorem markerFixed (h : Closed (routeOf k) A (i+1+j)) (hi : i+1+j ≤ 44)
    (w : Contacts.Path) (key : Label) :
    FixedMarker w i j (routeOf k)
      (A.filter fun x => markerKey w i j (routeOf k x)=key) key.1 key.2 := by
  constructor
  · apply closedSparse hi
    intro x hx y pre
    obtain ⟨mem,eq⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨h x mem y pre,Eq.trans ?_ eq⟩
    unfold markerKey
    apply Prod.ext
    · simp only [pre.1 (i+1) (by omega)]
    funext b
    by_cases lt : b<j
    · simp only [if_pos lt,pre.2 (i+1+b) (by omega)]
    simp only [if_neg lt]
  · intro x hx
    exact congrArg Prod.fst (mem_filter.mp hx).2
  intro x hx b hb
  have eq := congrArg (fun a : Label => a.2 b) (mem_filter.mp hx).2
  simpa only [markerKey,if_pos hb] using eq

theorem filteredPopulation (key : Core k → Label) (v : Label) :
    ((population k A).filter fun x => key (Reentry.draw k x).1=v) =
      population k (A.filter fun x => key x=v) := by
  ext x
  simp only [mem_filter,inPopulation]
#print axioms markerFixed
#print axioms filteredPopulation
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
