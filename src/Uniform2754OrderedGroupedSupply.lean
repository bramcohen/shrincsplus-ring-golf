import Uniform2754OrderedMarkerKey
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



variable {G d : ℕ} {accept : Bool → Prop} {charge : Lane → ℚ}

def Grouped (w : Contacts.Path) (s G d : ℕ) (p : Ticket → Contacts.Path)
    (U : Finset Ticket) (accept : Bool → Prop) (charge : Lane → ℚ) :=
  ∃ key : Ticket → Label,∀ y : Label,(U.filter fun x => key x=y).Nonempty →
    Supplied w s G d p (U.filter fun x => key x=y) accept charge

theorem groupedCore (hi : s ≤ 44) (key : Core k → Label)
    (supply : ∀ y : Label,(A.filter fun x => key x=y).Nonempty →
      Supplied w s G d (routeOf k) (A.filter fun x => key x=y) accept charge) :
    Grouped w s G d (Event.path k) (population k A) accept charge := by
  refine ⟨fun x => key (Reentry.draw k x).1,fun y => ?_⟩
  rw [filteredPopulation]
  rintro ⟨x,hx⟩
  exact (supply y ⟨_,inPopulation.mp hx⟩).tickets hi

theorem groupedMarker (h : Closed (routeOf k) A (i+1+j)) (hi : i+1+j ≤ 44)
    (bound : s ≤ 44)
    (supply : ∀ {T : Finset (Core k)} {y : Label},T ⊆ A → T.Nonempty →
      FixedMarker w i j (routeOf k) T y.1 y.2 →
      Supplied w s G d (routeOf k) T accept charge) :
    Grouped w s G d (Event.path k) (population k A) accept charge := by
  refine groupedCore bound (fun x => markerKey w i j (routeOf k x)) (fun y one => ?_)
  exact supply (y:=y) (filter_subset ..) one (markerFixed h hi w y)

theorem groupedPending (e : Slice k A w j P .pending)
    (lo : 27 ≤ j+1) (hi : j+1+lag ≤ 32) :
    Grouped w (j+1+lag) G d (Event.path k) (population k A)
      (fun _ => True) (usedRate (1/2048)) := by
  refine groupedCore (by omega) (fun x => ((routeOf k x).site 0,fun _ => false)) ?_
  rintro ⟨site,bits⟩ ⟨u,hu⟩
  have eq : (fun _ : ℕ => false)=bits := congrArg Prod.snd (mem_filter.mp hu).2
  subst bits
  have h : (A.filter fun x => ((routeOf k x).site 0,fun _ : ℕ => false)=
      (site,fun _ => false)) = fromSite k A site := by
    ext x
    simp [fromSite]
  rw [h]
  exact providePending e lo hi site ⟨u,(show u∈fromSite k A site by rw [←h];exact hu)⟩
#print axioms groupedMarker
#print axioms groupedPending
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
