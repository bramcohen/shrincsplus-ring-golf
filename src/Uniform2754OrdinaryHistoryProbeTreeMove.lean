import Uniform2754OrdinaryHistoryProbeTreeClass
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
variable {w a : Path} {s t n m : ℕ} {x y : Site}

theorem moveTrace (lo : 36 ≤ t) (hi : t<44) {u : ↥(entire w)}
    (free : u ∉ sitesOf w lo)
    {X Y : Leaves} (eq : wire X = wire Y)
    {ys : List Bool} (hy : ys ∈ paths X) (len : ys.length=45-t)
    (after : t < 36+u.val.1.val)
    (p : u.val.2=trace ys (t+1) (Sibling w t) (36+u.val.1.val)) :
    ∃ zs ∈ paths Y,u.val.2=trace zs (t+1) (Sibling w t) (36+u.val.1.val) := by
  let d := 36+u.val.1.val-(t+1)
  have h : d < ys.length := by dsimp [d];omega
  have e : 36+u.val.1.val=t+1+d := by dsimp [d];omega
  obtain ⟨xs,b,z,rfl,g⟩ := cutList ys d h
  rcases classify (xs++[b]) with ⟨r,k⟩|⟨f,r,k⟩
  · rw [List.length_append,List.length_singleton,g] at k
    have m : side r (d+1) (paths X) := ⟨z,by rw [←k];simpa using hy⟩
    rw [←reaches,reach,eq] at m
    obtain ⟨v,hv⟩ := (reaches Y r d).mp m
    rw [←k] at hv
    refine ⟨xs++b::v,by simpa using hv,?_⟩
    rw [e,←g] at p ⊢
    exact p.trans (Fin.ext ((traceLast xs b z _ _).trans (traceLast xs b v _ _).symm))
  have l := congrArg List.length k
  simp only [List.length_append,List.length_singleton,addressLen,g,Nat.succ.injEq] at l
  rw [l] at e
  rw [e] at p
  have i := (traceIff f xs b z (t+1) (Sibling w t) (g.trans l) (by omega)).mpr ⟨r,k.symm⟩
  exact False.elim (free (interior lo f e (p.trans i)))
#print axioms moveTrace
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
