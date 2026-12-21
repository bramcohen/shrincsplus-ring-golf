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

private theorem extraOne {I X : Type} [DecidableEq I] [Fintype I] [Fintype X]
    {U : I → Finset X} (x : X) (h : (Fintype.piFinset U).Nonempty) :
    (Fintype.piFinset (_root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.extra univ U)).Nonempty := by
  obtain ⟨a,ha⟩ := h
  refine ⟨fun j => j.elim x a,Fintype.mem_piFinset.mpr ?_⟩
  rintro (_|i)
  · exact mem_univ _
  exact Fintype.mem_piFinset.mp ha i

theorem FlagDeparture.lower {V : Finset (Fin n → Bool)} {ρ : Fin n → Lane → ℚ}
    {c : Fin n} {G : ℕ} {r r' : ℚ} (h : FlagDeparture B s G d V c ρ r t S)
    (le : r' ≤ r) : FlagDeparture B s G d V c ρ r' t S :=
  {h with bound := le.trans h.bound}

theorem earlyPrice (e : Option (Fin n) ≃ Fin (n+1))
    (U : Fin n → Finset (Core k)) (one : (Fintype.piFinset (tickets U)).Nonempty)
    (stop : pattern p.val d (len g d) x)
    (before : lag ≤ d) (lt : d<g) (hi : p.val+1+d < 36) (time : 4*B=p.val+1+lag)
    (accept : Option (Fin n) → Bool → Prop) (ρ : Option (Fin n) → Lane → ℚ)
    (hot : accept none true)
    (helpers : ∀ i,Grouped (Event.path k x) (4*B) (g-lag) (d-lag)
      (Event.path k) (tickets U i) (accept (some i)) (ρ (some i))) :
    ∃ S,FlagDeparture 0 (4*B) (g-lag) (d-lag) (selectedFlags (accept ∘ e.symm))
      (e none) (ρ ∘ e.symm) (original B U x) (tapeOf (Event.path k x)) S := by
  have center := earlyCarried (k:=k) (H:=fun _ => True) stop
    (fun _ _ _ _ _ _ => trivial) before lt hi
  have all : batchOf (fun _ : Ticket => True)=univ := by
    unfold batchOf
    ext y
    simp only [mem_filter,and_true]
  rw [all,←time] at center
  have src := extraOne x one
  obtain ⟨S,h⟩ := groupedPrice (w:=Event.path k x) (G:=g-lag) (d:=d-lag) (s:=4*B)
    e (by omega) (earlyPaths k x p d) _ src accept ρ none hot center
    (by rintro (_|i) ne;exact (ne rfl).elim;exact helpers i)
  exact ⟨S,h.lower (originalExtra (B:=B) (p:=p) (by omega) d U x)⟩
#print axioms earlyPrice
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
