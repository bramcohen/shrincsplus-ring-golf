import Uniform2754OrderedGroupedPrice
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


def PlainGroup (w : Contacts.Path) (s : ℕ) (p : Ticket → Contacts.Path)
    (U : Finset Ticket) (accept : Bool → Prop) (charge : Lane → ℚ) :=
  ∃ key : Ticket → Label,∀ y : Label,(U.filter fun x => key x=y).Nonempty →
    PlainSource w s p (U.filter fun x => key x=y) accept charge

theorem Grouped.plain {p : Ticket → Contacts.Path} {U : Finset Ticket}
    {accept : Bool → Prop} {charge : Lane → ℚ}
    (h : Grouped w s 0 0 p U accept charge) :
    PlainGroup w s p U accept charge := by
  obtain ⟨key,supply⟩ := h
  exact ⟨key,fun y one => (supply y one).plain⟩

def PlainCertificate (w : Contacts.Path) (s : ℕ) (accept : Fin n → Bool → Prop)
    (ρ : Fin n → Lane → ℚ) (cost : ℚ) :=
  ∃ U,(∀ k,stable (U k)) ∧
    (∀ x∈Fintype.piFinset U,flagAt (shiftGoal w) s x∈selectedFlags accept) ∧
    (∀ H∈selectedFlags accept,∀ k,PlainBill (shiftGoal w) (U k) s (H k) (fun l => ρ k l * (U k).card)) ∧
    cost ≤ seedAverage s (shiftGoal w) U

theorem plainGrouped (e : I ≃ Fin n) (hi : s ≤ 44) (paths : I → Ticket → Contacts.Path)
    (U : I → Finset Ticket) (source : (Fintype.piFinset U).Nonempty)
    (accept : I → Bool → Prop) (ρ : I → Lane → ℚ)
    (helpers : ∀ i,PlainGroup w s (paths i) (U i) (accept i) (ρ i)) :
    PlainCertificate w s (accept ∘ e.symm) (ρ ∘ e.symm)
      (_root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.mean U (fun a => avg (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.future s w (fun i => paths i (a i))))) := by
  unfold PlainGroup at helpers
  choose key pay using helpers
  obtain ⟨z,one,step⟩ := conditionMean U source key
    (fun a => avg (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.future s w (fun i => paths i (a i))))
  have full := one
  choose y hy using full
  obtain ⟨S,st,flags,fees,price⟩ := plainSources (w:=w) hi (paths ∘ e.symm)
    (strata U key z ∘ e.symm) ⟨y ∘ e.symm,Fintype.mem_piFinset.mpr (fun i => hy _)⟩
    (accept ∘ e.symm) (ρ ∘ e.symm) (fun i => pay (e.symm i) _ (one _))
  exact ⟨S,st,flags,fees,step.trans ((indexPrice e _ paths).trans price)⟩
#print axioms plainGrouped
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
