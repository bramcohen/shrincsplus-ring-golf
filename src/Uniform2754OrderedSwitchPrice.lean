import Uniform2754OrderedMaskSupply
import Uniform2754OrderedGroupedPrice
import Uniform2754OrderedEarlyCarrier
import Uniform2754OrderedOriginalExtra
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


theorem Supplied.grouped {path : Ticket → Contacts.Path} {T : Finset Ticket}
    {accept : Bool → Prop} {charge : Lane → ℚ} {G : ℕ}
    (h : Supplied w s G d path T accept charge) :
    Grouped w s G d path T accept charge := by
  refine ⟨fun _ => (w.site 0,fun _ => false),fun y one => ?_⟩
  rw [constantFilter one]
  exact h

theorem switchPrice (e : Option (Fin n) ≃ Fin (n+1))
    (U : Fin n → Finset (Core k)) (one : (Fintype.piFinset (tickets U)).Nonempty)
    (i : Fin n) (free : Exposed k (p.val+1+g) (onCore k (U i)))
    (stop : pattern p.val d (len g d) x)
    (before : lag ≤ d) (lt : d≤g) (late : d=g ∨ 36≤p.val+1+d)
    (lo : 26 ≤ p.val) (hi : p.val+1≤32) (short : lag≤3) (small : g≤8)
    (time : 4*B=p.val+1+lag)
    (accept : Option (Fin n) → Bool → Prop) (ρ : Option (Fin n) → Lane → ℚ)
    (hot : accept none true)
    (cold : accept (some i) = fun b => b=false)
    (fee : ρ (some i) = laneFee p.val (4*B) (g+1) 10)
    (helpers : ∀ j,j≠i → Grouped (Event.path k x) (4*B) (g-lag) (d-lag)
      (Event.path k) (tickets U j) (accept (some j)) (ρ (some j))) :
    ∃ S,FlagDeparture 0 (4*B) (g-lag) (d-lag) (selectedFlags (accept ∘ e.symm))
      (e none) (ρ ∘ e.symm) (continuation p B U i g x) (tapeOf (Event.path k x)) S := by
  have center := switchCarried stop free before lt (by omega) late
  rw [←time] at center
  obtain ⟨a,ha⟩ := one
  have src : (Fintype.piFinset (padSet (tickets U) i)).Nonempty := by
    refine ⟨fun j => j.elim (a i) a,Fintype.mem_piFinset.mpr ?_⟩
    rintro (_|j)
    · exact Fintype.mem_piFinset.mp ha i
    exact Fintype.mem_piFinset.mp ha j
  refine groupedPrice (w:=Event.path k x) (G:=g-lag) (d:=d-lag) (s:=4*B)
    e (by omega) (ticketRoles k x p g i) _ src accept ρ none hot center ?_
  rintro (_|j) ne
  · exact (ne rfl).elim
  by_cases eq : j=i
  · subst j
    rw [ticketRoles,if_pos rfl,cold,fee]
    exact (maskSupplied free ⟨a i,Fintype.mem_piFinset.mp ha i⟩ lo hi
      (by omega) (by omega) small).grouped
  rw [ticketRoles,if_neg eq]
  exact helpers j eq
#print axioms switchPrice
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
