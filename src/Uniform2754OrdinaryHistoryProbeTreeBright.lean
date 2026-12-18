import Uniform2754OrdinaryHistoryProbeTreeMoveHit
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
theorem centerDirect {a : Path} {c : PhysicalRanks.Column} {j : J} {ys : List Bool}
    (e : a.site 36=w.site 36)
    (h : serves w ranks a c j (.later t ys)) :
    Direct (unitTape a) w (fun _ => ranks.helper j) ranks.goal t := by
  obtain ⟨lo,hi,len,q⟩ := h
  rcases q with q|q
  · exact q
  by_cases p : a.site (t+1)=Sibling w t
  · exact Or.inl ⟨(),p⟩
  have k := tapeReach w.site w.dir w.follows 36 (t-36)
  rw [Nat.add_sub_of_le lo] at k
  obtain ⟨i,l,u,f,_⟩ := branchTrigger ys (by omega) (branchStep lo k) p q
  have z : frontier w (i-36) (a.site (36+(i-36))) := by
    rw [Nat.add_sub_of_le (by omega : 36 ≤ i)]
    exact f
  exact False.elim (noCenter z (by omega) e)

omit [Fintype J] in
theorem moveCenter (lo : 36 ≤ t) (hi : t<44)
    {X Y : Leaves} (hy : Y ∈ all (45-t)) (eq : wire X = wire Y)
    (keep : ∀ ys ∈ words (45-t),Probe.later t ys ∈ S)
    (b : Center.Word) (c : PhysicalRanks.Column) (j : J)
    (h : ∃ ys ∈ paths X,Probe.later t ys ∈ Center.bright ranks S w b c j) :
    ∃ ys ∈ paths Y,Probe.later t ys ∈ Center.bright ranks S w b c j := by
  obtain ⟨ys,z,q⟩ := h
  have k := (live X).mpr ⟨ys,z⟩
  rw [eq] at k
  obtain ⟨zs,g⟩ := (live Y).mp k
  obtain ⟨_,a,e,u,f⟩ := mem_filter.mp q
  have p : (completePath a c).site 36=w.site 36 := by
    rw [unchangedSite _ _ (by decide : 36 ≤ 44),e]
  exact ⟨zs,g,mem_filter.mpr ⟨keep zs (selected hy g),a,e,u,lo,hi,
    (memWords _ _).mp (selected hy g),Or.inl (centerDirect ranks p f)⟩⟩
#print axioms moveCenter
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
