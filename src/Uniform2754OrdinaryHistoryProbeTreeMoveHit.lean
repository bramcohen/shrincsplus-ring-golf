import Uniform2754OrdinaryHistoryProbeTreeMove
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

omit [Fintype J] in
theorem moveHit (lo : 36 ≤ t) (hi : t<44) {u : ↥(entire w)}
    (free : u ∉ sitesOf w lo)
    {X Y : Leaves} (hx : X ∈ all (45-t)) (hy : Y ∈ all (45-t)) (eq : wire X = wire Y)
    (keep : ∀ ys ∈ words (45-t),Probe.later t ys ∈ S)
    (a : Pattern u.val) (j : J)
    (h : ∃ ys ∈ paths X,Probe.later t ys ∈ recorded w ranks S (some ⟨u,a⟩,j)) :
    ∃ ys ∈ paths Y,Probe.later t ys ∈ recorded w ranks S (some ⟨u,a⟩,j) := by
  obtain ⟨b,k,e⟩ := reportExist u a
  have p (ys : List Bool) (g : ys ∈ words (45-t)) :
      Probe.later t ys ∈ recorded w ranks S (some ⟨u,a⟩,j) ↔
      (36+u.val.1.val ≤ t ∧ Direct (unitTape (completePath b a.1)) w
        (fun _ => ranks.helper j) ranks.goal t) ∨
      (t < 36+u.val.1.val ∧ u.val.2 = trace ys (t+1) (Sibling w t) (36+u.val.1.val)) := by
    rw [←e,exactRecord k (keep ys g)]
    exact beforeOrAfter e lo hi ((memWords _ _).mp g)
  obtain ⟨ys,g,q⟩ := h
  rcases (p ys (selected hx g)).mp q with z|⟨l,z⟩
  · have r := (live X).mpr ⟨ys,g⟩
    rw [eq] at r
    obtain ⟨zs,jz⟩ := (live Y).mp r
    exact ⟨zs,jz,(p zs (selected hy jz)).mpr (Or.inl z)⟩
  obtain ⟨zs,jz,m⟩ := moveTrace lo hi free eq g ((memWords _ _).mp (selected hx g)) l z
  exact ⟨zs,jz,(p zs (selected hy jz)).mpr (Or.inr ⟨l,m⟩)⟩
#print axioms moveHit
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
