import Uniform2754OrdinaryHistoryProbeTreeBright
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

theorem switchProbe (R A : Finset Probe) (X Y : Leaves)
    (eq : (∃ ys ∈ paths X,Probe.later t ys ∈ A) ↔ (∃ ys ∈ paths Y,Probe.later t ys ∈ A)) :
    (∀ q ∈ R ∪ family t (paths X),q ∉ A) ↔ (∀ q ∈ R ∪ family t (paths Y),q ∉ A) := by
  simp only [family,forall_mem_union,forall_mem_image]
  refine and_congr_right fun _ => ?_
  simpa only [not_exists,not_and] using not_congr eq

variable (lo : 36 ≤ t) (hi : t<44)
    (keep : ∀ ys ∈ words (45-t),Probe.later t ys ∈ S)
    {X Y : Leaves} (hx : X ∈ all (45-t)) (hy : Y ∈ all (45-t)) (eq : wire X = wire Y)
    (R : Finset Probe)

include lo hi keep hx hy eq in
theorem switchOuter {u : ↥(entire w)} (free : u ∉ sitesOf w lo) :
    Center.occupancy v S w ranks (R ∪ family t (paths X)) u =
    Center.occupancy v S w ranks (R ∪ family t (paths Y)) u := by
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro j _
  have h := switchProbe R (recorded w ranks S (some ⟨u,a⟩,j)) X Y (t:=t)
    ⟨moveHit ranks lo hi free hx hy eq keep a j,moveHit ranks lo hi free hy hx eq.symm keep a j⟩
  simp only [h]

include lo hi keep hx hy eq in
omit [Fintype J] in
theorem switchCenter {N : Type} (c : N → PhysicalRanks.Column) (j : N → J) (i : N) :
    Center.silentWords ranks S c j w (R ∪ family t (paths X)) i =
    Center.silentWords ranks S c j w (R ∪ family t (paths Y)) i := by
  ext b
  simp only [Center.silentWords,mem_filter]
  exact and_congr_right fun _ => switchProbe R _ X Y
    ⟨moveCenter ranks lo hi hy eq keep b (c i) (j i),
     moveCenter ranks lo hi hx eq.symm keep b (c i) (j i)⟩
#print axioms switchOuter
#print axioms switchCenter
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
