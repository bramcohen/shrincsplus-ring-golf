import Uniform2754OrdinaryHistoryProbeTreeHold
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

namespace Tree
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

variable {N : Type} [Fintype N] (c : N → PhysicalRanks.Column) (j : N → J)
    (lo : 36 ≤ t) (hi : t<44)
    (keep : ∀ ys ∈ words (45-t),Probe.later t ys ∈ S)
    (R : Finset Probe)

variable [DecidableEq J] (j0 : J)

include hi keep in
theorem contraction (tot : ∑ i,v i=1) (w : Path) (r : ℕ)
    (other : ∀ ys,Probe.later t ys ∉ R) :
    (∑ U ∈ (words (45-t)).powerset,(-1:ℚ)^U.card *
      (Center.margin j0 v S w ranks (R ∪ family t U)^r *
       survive ranks S w c j (R ∪ family t U))) =
    answers (45-t) r
      (fun p => remaining v ranks S w lo
        (R ∪ family t (paths (chooseTree (45-t) p))))
      (fun p => survive ranks S w c j
        (R ∪ family t (paths (chooseTree (45-t) p)))) := by
  refine priceInterior v ranks tot w lo hi keep r _ _
    (fun U => Center.margin j0 v S w ranks (R ∪ family t U)^r *
       survive ranks S w c j (R ∪ family t U)) ?_
  intro x hx
  have k := hold (w:=w) v ranks c j lo hi keep R hx
  rw [k.1,k.2]
  refine congrArg (fun z : ℚ => z^r * survive ranks S w c j (R ∪ family t (paths x))) ?_
  rw [Center.marginEq j0 v S tot,remaining]
  let L := family t (paths x)
  have h : (∑ u ∈ sitesOf w lo,Center.occupancy v S w ranks (R ∪ L) u) =
      ∑ u ∈ sitesOf w lo,Center.occupancy v S w ranks L u := by
    apply sum_congr rfl
    exact fun u hu => isolate v ranks w lo hi _ _ (by intro ys;simp [other]) u hu
  rw [←sum_sdiff (subset_univ (sitesOf w lo)),h,sub_add_eq_sub_sub]
#print axioms contraction
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
