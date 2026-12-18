import Uniform2754OrdinaryHistoryProbeRimDecode
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

theorem recovered (need : ∀ q ∈ S,required q) (h : R ⊆ S) :
    pickups (decode R) (final R) 36 8 = R := by
  refine Subset.antisymm (onlyMembers _ _ _) ?_
  have take (n t : ℕ) (m : t+n=44) :
      ∀ q ∈ R,future t q → q ∈ pickups (decode R) (final R) t n := by
    induction n generalizing t with
    | zero =>
      intro q hq g
      have p := need q (h hq)
      cases q with
      | early | cover => exact False.elim p
      | later u ys =>
        change t ≤ u at g
        obtain ⟨_,k,_⟩ := p
        omega
      | last i => exact mem_inter.mpr ⟨hq,mem_image_of_mem _ (mem_univ _)⟩
    | succ n ih =>
      intro q hq g
      rw [pickups,mem_union]
      by_cases k : future (t+1) q
      · exact Or.inr (ih _ (by omega) q hq k)
      left
      cases q with
      | early | cover => exact False.elim g
      | last => exact False.elim (k trivial)
      | later u ys =>
        change t ≤ u at g
        change ¬ t+1 ≤ u at k
        have e : t=u := by omega
        subst u
        have p := need _ (h hq)
        rw [(decoded R t).2]
        exact mem_image.mpr ⟨ys,mem_filter.mpr ⟨(memWords _ _).mpr p.2.2,hq⟩,rfl⟩
  intro q hq
  apply take 8 36 rfl _ hq
  have p := need _ (h hq)
  cases q with
  | early | cover => exact False.elim p
  | later => exact p.1
  | last => trivial
#print axioms recovered
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
