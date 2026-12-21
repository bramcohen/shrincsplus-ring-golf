import Uniform2754OrderedEdgeBase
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
theorem Edge.pin {t : ℕ} {y : Site} {V : Finset Seed}
    (o : Edge w D i j cut P) (sub : V ⊆ D) (endAt : t ≤ 44)
    (lane : i+1+L ≤ t) (wait : ∀ x ∈ V, i+1+10 ≤ t)
    (hits : ∀ x ∈ V, (play x).site t = y) :
    Sparse play blank V t (feeAt P 10 L j) := by
  rcases V.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · intro U hu _
    rw [subset_empty.mp hu,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (sparseNonneg _ o.sparse) (by unfold Reentry.Partial.Ordered.reuse;positivity)
  have wtime := wait x hx
  have := o.short
  have old : Sparse play blank V (i+1+j) P :=
    fun U hu eq => o.sparse U (hu.trans sub) eq
  refine Reentry.Partial.Ordered.laterSite old
    (z:=(play x).site (i+1+j)) ?_ (k:=max 10 L-j) (by omega) endAt hits
  intro a ha
  exact o.fixed a (sub ha) x (sub hx)

theorem Edge.direct (o : Edge w D i j cut P) (stop : s+4 ≤ 36)
    (ok : r.valid) (use : r.toll=1) (lane : i+1+L ≤ s+r.first)
    (real : ∀ x∈D, Models (play x) w s r) :
    ready w (s+4) D (.ordinary (Credit.done s r (feeAt P 10 L j))) := by
  have act : r≠.dark := by rintro rfl;contradiction
  obtain ⟨_,_,_⟩ := Run.span ok act
  apply directReady ok act stop real
  refine o.pin (Subset.refl _) (by omega) lane ?_ (fun x hx => (Reentry.contact (real x hx) use).2)
  intro x hx
  have e := usedAlias _ _ (Reentry.contact (real x hx) use).1
  rw [show s+r.first=i+1+(s+r.first-(i+1)) by omega] at e
  have := o.waitAlias x hx _ e
  omega

theorem Edge.visitAge {b h v : ℕ} (o : Edge w D i j cut P)
    (after : i+1 ≤ b) (avoid : b ≠ cut) {a : Seed} (mem : a ∈ D)
    (hit : inGroup (play a) w b 8 h v) :
    i+1+10 ≤ b+1+h := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le after
  obtain ⟨y,lo,hi,pt⟩ := inGroup.hit hit
  have := size_pos h
  have later : markAt (play a) w (i+1+u) h y := ⟨lo,by omega,pt⟩
  have := o.waitMark a mem _ _ _ avoid later (by omega)
  omega

theorem Edge.ticket (o : Edge w D i j cut P) (time : visit.block=s)
    (after : i+1 ≤ visit.date) (avoid : visit.date ≠ cut) (lane : i+1+L ≤ visit.date+1+visit.grade)
    (real : ∀ x ∈ D,visit.holds (play x) w) :
    ready w (s+4) D (.marked visit (feeAt P 10 L j)) := by
  refine ticketReady (mul_nonneg (sparseNonneg _ o.sparse) (by unfold Reentry.Partial.Ordered.reuse;positivity)) time real ?_
  intro V r k lo hi sub group U inc same
  have early : visit.date < 36 := visit.early
  have stop : visit.date+1+r ≤ 44 := by omega
  have ord : i+1+L ≤ visit.date+1+r := by omega
  rcases U.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · intro W hw _
    rw [subset_empty.mp hw,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (sparseNonneg _ o.sparse) (by unfold Reentry.Partial.Ordered.reuse;positivity)
  exact o.pin (inc.trans sub) stop ord
    (fun x hx => o.visitAge after avoid (sub (inc hx)) (group x (inc hx)))
    (fun x hx => same x hx a ha)
#print axioms Edge.direct
#print axioms Edge.ticket
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
