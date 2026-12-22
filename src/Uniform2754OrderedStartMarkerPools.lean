import Uniform2754OrderedStartFirst
import Uniform2754CompleteQuotientOff
import Uniform2754CompleteReparent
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
set_option Elab.async false

namespace Coins.Account.Opening
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n B s g : ℕ} {bs : List ℕ} {K T : Finset (Fin n)}
    {v : DrawRanks n} {S : Fin n → Finset Seed} {t : Tape} {c : Fin n → Account}
    {u : Archive n} {x : Fin n → Seed} {i : Fin n}


open CarrierEncode.OwnerCode
open _root_.Short2755.Primary.RootGame.Alias29 (Site)

variable {j h : ℕ} {z : ℤ} {w : Contacts.Path} {V : Finset Seed} {p : ℚ}

/-- The price function at one marker includes unused seeds at their actual
cardinality. A reused marker pays the first-use tariff on the indicated mass. -/
def Priced (j s : ℕ) (w : Contacts.Path) (V : Finset Seed) (R : Lane → ℚ) :=
  ∃ age spent mass, FirstUse.Entry play w V (j+1) age spent mass ∧
    R = FirstUse.charge V mass (j+1) age spent s

theorem pricedVisit (early : j+1 ≤ 26) (small : h ≤ 8) (outer : z < size h)
    (nn : 0 ≤ p) (bd : Coins.Density.bounded (j+1+h) V p)
    (hits : ∀ x ∈ V, markAt (play x) w j h z) :
    Priced j s w V (FirstUse.charge V (p * 2^46) (j+1) (if z=0 then 9 else 10) h s) := by
  refine ⟨_,_,_,FirstUse.ordinary early small outer ?_ hits,rfl⟩
  exact sparseOfBound (by omega) nn bd (fun x hx y hy =>
    FrameOf.siteUnique (hits x hx).2.2 (hits y hy).2.2)

theorem pricedOff {k : Fin 3} {root : Site} (hu : root.val < Event.width k)
    (early : j+1 ≤ 26) (small : h ≤ 8) (outer : z < size h)
    (inside : V ⊆ off k root) (hits : ∀ x ∈ V, markAt (play x) w j h z) :
    Priced j s w V (FirstUse.charge V ((offCap k (j+1+h) : ℚ) / 2^(j+1+h) * 2^46)
      (j+1) (if z=0 then 9 else 10) h s) := by
  refine pricedVisit early small outer (by positivity) ?_ hits
  intro key
  have sub : Coins.Density.fiber V key ⊆ Coins.Density.fiber (off k root) key :=
    filter_subset_filter _ inside
  exact (Nat.cast_le.mpr (card_le_card sub)).trans (offBound hu (by omega) key)

theorem pricedDormant (early : j+1 ≤ 26) (small : h ≤ 8)
    (inside : ∀ x ∈ V, FirstUse.route w j h x) :
    Priced j s w V (FirstUse.charge V ((2:ℚ)^46 / 2^(h+1)) (j+1) 10 (h+1) s) :=
  ⟨_,_,_,FirstUse.routeEntry early small inside,rfl⟩

theorem markersOfPools {I : Finset (Fin n)} {R : Fin n → Lane → ℚ}
    (lo : j+1 ≤ s) (hi : s ≤ j+1+3) (fresh : ∀ i ∈ I, c i = .ordinary .fresh)
    (paid : ∀ i ∈ I, Priced j s (goal B t) (S i) (R i)) :
    Markers B (j+1) s t S c I R :=
  ⟨Nat.succ_pos _,lo,hi,fresh,paid⟩

#print axioms pricedVisit
#print axioms pricedOff
#print axioms pricedDormant
#print axioms markersOfPools
end Coins.Account.Opening
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
