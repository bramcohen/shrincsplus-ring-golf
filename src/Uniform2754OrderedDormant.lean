import Uniform2754OrderedOwnerTicket
import Uniform2754OrderedOwnerTerminal
import Uniform2754OrderedEdgeTerminal
import Uniform2754OrderedOwnerSeeds
import Uniform2754OrderedSeenRows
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

/-- An owner stays dormant until the first independently paid requirement. -/
structure Dormant (w : Contacts.Path) (D : Finset Seed) (i cut : ℕ) (fee : ℕ → ℚ) : Prop where
  low : ∀ L, 0 ≤ fee L
  inactive : ∀ s, i+1 ≤ s → s ≤ 36 → ∀ a∈D, (play a).site s ≠ w.site s
  waitAlias : ∀ a∈D, ∀ h, AliasSite ((play a).site (i+1+h)) (w.site (i+1+h)) → 9 ≤ h
  waitVisit : ∀ a∈D, ∀ b h v, i+1 ≤ b → b≠cut →
    inGroup (play a) w b 8 h v → i+1+9 ≤ b+1+h
  direct : ∀ {s L : ℕ} {r : Run}, s+4 ≤ 36 → r.valid → r.toll=1 → i+1+L ≤ s+r.first →
    (∀ x∈D,Models (play x) w s r) →
    ready w (s+4) D (.ordinary (Credit.done s r (fee L)))
  ticket : ∀ {s L : ℕ} {u : Visit}, u.block=s → i+1 ≤ u.date → u.date≠cut →
    i+1+L ≤ u.date+1+u.grade → (∀ x∈D,u.holds (play x) w) →
    ready w (s+4) D (.marked u (fee L))
  terminal : ∀ {L}, i+1+L ≤ 36 → finish w D .b (fee L)

theorem Owner.dormant (o : Owner w D i j δ ξ P) (lo : 26 ≤ i) (hi : i+1 ≤ 32) :
    Dormant w D i 0 (fun L => feeAt P δ L j) where
  low _ := mul_nonneg (sparseNonneg _ o.sparse) (by unfold Reentry.Partial.Ordered.reuse;positivity)
  inactive _ := o.inactive lo
  waitAlias a ha _ e := ((returnAlias (o.mark a ha) o.short e).resolve_left
    (fun k => o.outer.ne k.2)).1
  waitVisit a ha _ _ _ first _ e := by
    have := o.visitAge first ha e
    have := o.wait9
    omega
  direct := o.direct
  ticket time after _ := o.ticket time after
  terminal := o.finalOffer hi

theorem Edge.dormant (o : Edge w D i j cut P) (lo : 26 ≤ i) (hi : i+1 ≤ 32) :
    Dormant w D i cut (fun L => feeAt P 10 L j) where
  low _ := mul_nonneg (sparseNonneg _ o.sparse) (by unfold Reentry.Partial.Ordered.reuse;positivity)
  inactive s before last a ha := by
    rw [show s=i+1+(s-(i+1)) by omega]
    exact o.away a ha _ (by omega)
  waitAlias a ha h e := le_trans (by decide : 9 ≤ 10) (o.waitAlias a ha h e)
  waitVisit a ha _ _ _ first ne e := by
    have := o.visitAge first ne ha e
    omega
  direct := o.direct
  ticket := o.ticket
  terminal := o.finalOffer hi

#print axioms Owner.dormant
#print axioms Edge.dormant
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
