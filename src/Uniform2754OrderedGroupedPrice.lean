import Uniform2754OrderedGroupedSupply
import Uniform2754OrderedIndexedSupply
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


open _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing (future)
variable {I : Type} [Fintype I] [DecidableEq I]

theorem constantFilter {U : Finset Ticket} {a y : Label}
    (one : (U.filter fun _ => a=y).Nonempty) :
    (U.filter fun _ => a=y)=U := by
  obtain ⟨x,hx⟩ := one
  exact filter_true_of_mem fun _ _ => (mem_filter.mp hx).2

theorem groupedPrice (e : I ≃ Fin n) (hi : s ≤ 44) (paths : I → Ticket → Contacts.Path)
    (U : I → Finset Ticket) (source : (Fintype.piFinset U).Nonempty)
    (accept : I → Bool → Prop) (ρ : I → Lane → ℚ) (c : I)
    (hot : accept c true)
    (center : Carried w s G d (paths c) (U c))
    (helpers : ∀ i,i≠c → Grouped w s G d (paths i) (U i) (accept i) (ρ i)) :
    ∃ S,FlagDeparture 0 s G d (selectedFlags (accept ∘ e.symm)) (e c) (ρ ∘ e.symm)
      (_root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.mean U (fun a => avg (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.future s w (fun i => paths i (a i))))) (tapeOf w) S := by

  let fixed : Label := (w.site 0,fun _ => false)
  have keys (i : I) : ∃ key : Ticket → Label,(i=c → key=fun _ => fixed) ∧
      (i≠c → ∀ y : Label,((U i).filter fun x => key x=y).Nonempty →
        Supplied w s G d (paths i) ((U i).filter fun x => key x=y) (accept i) (ρ i)) := by
    by_cases eq : i=c
    · exact ⟨fun _ => fixed,fun _ => rfl,fun ne => (ne eq).elim⟩
    obtain ⟨key,h⟩ := helpers i eq
    exact ⟨key,fun same => (eq same).elim,fun _ => h⟩
  choose key base pay using keys
  refine indexedSupply e hi paths U source key accept ρ c hot ?_
    (fun z one i ne => pay i ne (z i) (one i))
  intro z one
  have h := one c
  unfold strata at h ⊢
  rw [base c rfl] at h ⊢
  rw [constantFilter h]
  exact center
#print axioms groupedPrice
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
