import Uniform2754OrderedOfferFinish
import Uniform2754ChainOrderedProofReceipt
import Uniform2754OrderedEdgePin
import Uniform2754OrderedOwnerStrict
import Uniform2754OrderedOwnerEdge
import Uniform2754OrderedOwnerDirect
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


variable {cut d : ℕ}
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered (Demand8 Cold8)

theorem Edge.demand {t : ℕ} (o : Edge w D i j cut P)
    (hi : i+1 ≤ 32) {a : Seed} (mem : a ∈ D)
    (hit : Demand8 w t ((play a).site t)) :
    36 ≤ t ∧ t ≤ 44 ∧ i+1+10 ≤ t := by
  have earlyCut := o.before
  rcases hit with e|⟨lo,top,b,q⟩|⟨top,d,k,_,y,lo,up,q⟩
  · omega
  · refine ⟨lo,top.le,?_⟩
    have e : AliasSite ((play a).site t) (w.site t) := by
      rw [q]
      cases b <;> simp [AliasSite,Reentry.source,Geometry.same]
      omega
    rw [show t=i+1+(t-(i+1)) by omega] at e
    have := o.waitAlias a mem _ e
    omega
  simp only [Reentry.Partial.letter,Prod.mk.injEq] at q
  obtain ⟨rfl,h⟩ := q
  have := size_pos k
  have early : i+1+(36+d.val-(i+1))=36+d.val := by omega
  have v : markAt (play a) w (i+1+(36+d.val-(i+1))) k y := by
    rw [early]
    refine ⟨lo,by omega,?_⟩
    change (Reentry.Partial.frame w (36+d.val)).atSite k
      ((play a).site (36+d.val+1+k)) (1024+y)
    rw [h]
    exact atTarget ..
  have := o.waitMark a mem _ _ _ (by omega) v (by omega)
  omega

theorem Edge.finalOffer (o : Edge w D i j cut P) (hi : i+1 ≤ 32)
    (lane : i+1+L ≤ 36) :
    finish w D .b (feeAt P 10 L j) := by
  refine ⟨by intro h;contradiction,?_⟩
  intro h plain _ ok
  rcases plain with rfl|rfl
  · let U := D.filter fun r => ((play r).site 36=w.site 36 ↔ Status.pending.live=true)
    have sub : U ⊆ D := filter_subset _ _
    have pos : 0 ≤ feeAt P 10 L j :=
      mul_nonneg (sparseNonneg _ o.sparse) (by unfold Reentry.Partial.Ordered.reuse;positivity)
    have cold : Cold8 play w U (feeAt P 10 L j) := by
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
#print axioms Edge.finalOffer
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
