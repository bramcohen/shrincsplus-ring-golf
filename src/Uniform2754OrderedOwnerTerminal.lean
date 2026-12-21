import Uniform2754OrderedOfferFinish
import Uniform2754ChainOrderedProofReceipt
import Uniform2754OrderedOwnerDemand
import Uniform2754OrderedLaneAge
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
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}


namespace Offers

open Reentry.Partial.Ordered
open _root_.Uniform2754.OrderedAssign
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {D : Finset Seed} {P : ℚ} {r : Run} {visit : Visit} {i j δ L : ℕ} {ξ : ℤ}



open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered (Demand8 Cold8)


theorem Owner.finalOffer (o : Owner w D i j δ ξ P) (hi : i+1 ≤ 32)
    (lane : i+1+L ≤ 36) :
    finish w D .b (feeAt P δ L j) := by
  refine ⟨by intro h;contradiction,?_⟩
  intro h plain _ ok
  rcases plain with rfl|rfl
  · let U := D.filter fun r => ((play r).site 36=w.site 36 ↔ Status.pending.live=true)
    have sub : U ⊆ D := filter_subset _ _
    have pos : 0 ≤ feeAt P δ L j :=
      mul_nonneg (sparseNonneg _ o.sparse) (by unfold Reentry.Partial.Ordered.reuse;positivity)
    have cold : Cold8 play w U (feeAt P δ L j) := by
      refine ⟨pos,fun a ha eq => Bool.false_ne_true ((mem_filter.mp ha).2.mp eq),?_⟩
      intro b y req V inc same
      rcases V.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
      · intro W hw _
        rw [subset_empty.mp hw,card_empty,Nat.cast_zero,zero_mul]
        exact pos
      have e := o.demand hi (sub (inc hx)) (by rw [same x hx];exact req)
      exact o.pin (inc.trans sub) e.2.1 (lane.trans e.1) (fun _ _ => e.2.2) same
    exact ⟨_,cold.input le_rfl,le_rfl⟩
  exact False.elim (by have := ok.mp rfl;contradiction)
#print axioms Owner.finalOffer
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
