import Uniform2754OrderedOfferEntry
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

def feeAt (P : ℚ) (δ L j : ℕ) := P * reuse (max δ L - j)

structure Owner (w : Contacts.Path) (D : Finset Seed) (i j δ : ℕ) (ξ : ℤ) (P : ℚ) : Prop where
  short : j ≤ 8
  early : i+1+j ≤ 44
  outer : ξ < size j
  wait9 : δ = 9 ∨ δ = 10
  far : ξ = 0 → δ = 9
  mark : ∀ x ∈ D, markAt (play x) w i j ξ
  sparse : Sparse play blank D (i+1+j) P


theorem Owner.pin {t : ℕ} {y : Site} {V : Finset Seed}
    (o : Owner w D i j δ ξ P) (sub : V ⊆ D) (endAt : t ≤ 44)
    (lane : i+1+L ≤ t) (wait : ∀ x ∈ V, i+1+δ ≤ t)
    (hits : ∀ x ∈ V, (play x).site t = y) :
    Sparse play blank V t (feeAt P δ L j) := by
  rcases V.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · intro U hu _
    rw [subset_empty.mp hu,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (sparseNonneg _ o.sparse) (by unfold Reentry.Partial.Ordered.reuse;positivity)
  have wtime := wait x hx
  have := o.short
  have := o.wait9
  have old : Sparse play blank V (i+1+j) P :=
    fun U hu eq => o.sparse U (hu.trans sub) eq
  refine Reentry.Partial.Ordered.laterSite old
    (z:=(play x).site (i+1+j)) ?_ (k:=max δ L-j) (by omega) endAt hits
  intro a ha
  exact FrameOf.siteUnique (o.mark a (sub ha)).2.2 (o.mark x (sub hx)).2.2

theorem Owner.direct (o : Owner w D i j δ ξ P) (stop : s+4 ≤ 36)
    (ok : r.valid) (use : r.toll=1) (lane : i+1+L ≤ s+r.first)
    (real : ∀ x∈D, Models (play x) w s r) :
    ready w (s+4) D (.ordinary (Credit.done s r (feeAt P δ L j))) := by
  have act : r≠.dark := by rintro rfl;contradiction
  obtain ⟨_,_,_⟩ := Run.span ok act
  apply directReady ok act stop real
  refine o.pin (Subset.refl _) (by omega) lane ?_ (fun x hx => (Reentry.contact (real x hx) use).2)
  intro x hx
  have e := usedAlias _ _ (Reentry.contact (real x hx) use).1
  rw [show s+r.first=i+1+(s+r.first-(i+1)) by omega] at e
  obtain ⟨h,q⟩ := (returnAlias (o.mark x hx) o.short e).resolve_left (fun a => o.outer.ne a.2)
  have a := o.far
  have b := o.wait9
  by_cases near : s+r.first-(i+1) = 9
  · have := a (q near)
    omega
  omega

#print axioms Owner.direct
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
