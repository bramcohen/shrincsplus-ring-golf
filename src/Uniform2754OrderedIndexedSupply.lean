import Uniform2754OrderedSuppliedPrice
import Uniform2754OrderedConditionMean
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
variable {I X Y : Type} [Fintype I] [DecidableEq I] [DecidableEq Y]

theorem indexedSupply (e : I ≃ Fin n) (hi : s ≤ 44) (paths : I → X → Contacts.Path)
    (U : I → Finset X) (source : (Fintype.piFinset U).Nonempty)
    (key : I → X → Y) (accept : I → Bool → Prop) (ρ : I → Lane → ℚ) (c : I)
    (hot : accept c true)
    (center : ∀ z,(∀ i,(strata U key z i).Nonempty) →
      Carried w s G d (paths c) (strata U key z c))
    (helpers : ∀ z,(∀ i,(strata U key z i).Nonempty) → ∀ i,i≠c →
      Supplied w s G d (paths i) (strata U key z i) (accept i) (ρ i)) :
    ∃ S,FlagDeparture 0 s G d (selectedFlags (accept ∘ e.symm)) (e c) (ρ ∘ e.symm)
      (_root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.mean U (fun a => avg (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.future s w (fun i => paths i (a i))))) (tapeOf w) S := by
  obtain ⟨z,one,step⟩ := conditionMean U source key
    (fun a => avg (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.future s w (fun i => paths i (a i))))
  have nonempty := one
  choose y hy using nonempty
  obtain ⟨S,h⟩ := suppliedPrice (w:=w) (G:=G) (d:=d) hi (paths ∘ e.symm)
    (strata U key z ∘ e.symm) ⟨y ∘ e.symm,Fintype.mem_piFinset.mpr (fun i => hy _)⟩
    (accept ∘ e.symm) (ρ ∘ e.symm) (e c)
    (by simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hot)
    (by simpa only [Function.comp_apply,Equiv.symm_apply_apply] using center z one)
    (fun i ne => helpers z one (e.symm i) (fun eq => ne ((e.symm_apply_eq).mp eq)))
  exact ⟨S,{ h with bound := step.trans ((indexPrice e _ paths).trans h.bound) }⟩
#print axioms indexedSupply
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
