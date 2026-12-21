import Uniform2754ChainOrderedProofReceipt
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



open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered (Demand8 Cold8)

theorem Owner.demand {t : ℕ} (o : Owner w D i j δ ξ P)
    (hi : i+1 ≤ 32) {a : Seed} (mem : a ∈ D)
    (hit : Demand8 w t ((play a).site t)) :
    36 ≤ t ∧ t ≤ 44 ∧ i+1+δ ≤ t := by
  have w9 := o.wait9
  rcases hit with e|⟨lo,top,b,q⟩|⟨top,d,k,_,y,lo,up,q⟩
  · omega
  · refine ⟨lo,top.le,?_⟩
    have e : AliasSite ((play a).site t) (w.site t) := by
      rw [q]
      cases b <;> simp [AliasSite,Reentry.source,Geometry.same]
      omega
    rw [show t=i+1+(t-(i+1)) by omega] at e
    obtain ⟨h,u⟩ := (returnAlias (o.mark a mem) o.short e).resolve_left (fun r => o.outer.ne r.2)
    by_cases near : t-(i+1)=9
    · have := o.far (u near)
      omega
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
  obtain ⟨lim,edge⟩ := laterOuter (o.mark a mem) o.short o.outer v (by omega)
  by_cases near : 36+d.val-(i+1)+1+k=9
  · have := o.far (edge near)
    omega
  omega
#print axioms Owner.demand
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
