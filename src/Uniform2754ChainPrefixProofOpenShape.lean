import Uniform2754ChainPrefixProofOpenDescription
import Uniform2754ChainRepairGapPhysical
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
namespace GapEdges
open LateCount.Full
variable {k : Fin 3} {n i : ℕ} {x : Ticket} {H : Fin n → Ticket → Prop}
    {rates : Fin n → ℚ} {T : Finset (Fin n)} {A : Bucket n → Prop}

open GapReceipt PhysicalRanks
theorem sideContinued (v : SideDescription k n i x H rates T A)
    (ss : Fin n → List Stop)
    (exposed : ∀ a ∈ T, Exposed k (i+1+(v.z a).i) (H a))
    (ok : ∀ a ∈ T, HighSource.legal (i+1+(v.z a).i) (ss a)) :
    probability (fun b : Bucket n => A b ∧ ∀ a ∈ T, meetsStops k (ss a) (b a)) ≤
      probability (history H) * 2 *
      (∏ a ∈ T, rates a * (degreeScale k.val (i+1)/2048)) *
      ∏ a ∈ T, chainPrice (i+1+(v.z a).i) (ss a) := by
  let P := fun a => matchesAt k (Event.path k x) i (v.z a)
  let G := includeHits H P T
  let times := fun a => i+1+(v.z a).i
  have sub (b : Bucket n) : A b → history G b := by
    dsimp only [G]
    rw [included]
    exact v.covered b
  let u : SideDescription k n i x H rates T (history G) :=
    { v with covered := fun b h => by rw [included] at h;exact h }
  have openAfter (a : Fin n) (ha : a∈T) : Exposed k (times a) (G a) := by
    intro t ht w y b e
    refine ⟨exposed a ha t ht w y b e.1,?_⟩
    intro q
    have hh := v.bounds a (v.split ▸ ha)
    have site := exposedSite k (hh.trans (by decide)) ((Event.path k y).site (times a)) t ht w y b rfl
    unfold P matchesAt
    rw [site]
    exact e.2 q
  refine le_trans ?_ ((continued k G T times ss openAfter ok).trans
    (mul_le_mul_of_nonneg_right (sideCost u) (prod_nonneg fun _ _ => chainNN _ _)))
  exact probMono (fun b h => ⟨sub b h.1,h.2⟩)


theorem sideShape {h : ℕ} {xs : Demand n} {p : Tapes (Fin n)} (v : SideDescription k n i x H rates (owners xs) A)
    (e : Listed (firstFrame k x i) p (i+1) h xs)
    (hh : h≤11) (last : i+h≤46)
    (z : ∀ a ∈ owners xs, v.z a=heads xs a)
    (exposed : ∀ a ∈ owners xs, Exposed k (i+1+(heads xs a).i) (H a)) :
    probability (fun b : Bucket n => A b ∧ shape k (Event.path k x) i xs b) ≤
      probability (history H) * 2 *
      (∏ a ∈ owners xs, rates a * (degreeScale k.val (i+1)/2048)) * returnPrice xs := by
  have ok (a : Fin n) (ha : a∈owners xs) :
      HighSource.legal (i+1+(v.z a).i) (laterStops p i xs a) := by
    rw [z a ha]
    exact GapReceipt.stopsOK (w:=Event.path k x) (i:=i) e hh last a
  have bound := sideContinued v (laterStops p i xs)
    (fun a ha => by rw [z a ha];exact exposed a ha) ok
  have eq : (∏ a ∈ owners xs, chainPrice (i+1+(v.z a).i) (laterStops p i xs a)) =
      returnPrice xs := by
    apply prod_congr rfl
    intro a ha
    rw [z a ha,stopCost]
  rw [eq] at bound
  refine le_trans ?_ bound
  apply probMono
  exact fun b g => ⟨g.1,((GapReceipt.shapeIff (w:=Event.path k x) (i:=i) k b e hh).mp g.2).2⟩


#print axioms sideShape
end GapEdges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
