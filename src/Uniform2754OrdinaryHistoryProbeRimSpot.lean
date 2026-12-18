import Uniform2754OrdinaryHistoryProbeRimCompact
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

local instance rcSpotProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

def spot (w : Path) (lo : 36 ≤ t) (hi : t+n ≤ 45) (j : Fin (2^n+1)) : StampKey w :=
  ⟨(⟨t+n-36,by omega⟩,mark (w.site t) n j.val),
    mem_filter.mpr ⟨mem_univ _,targetMark w lo (Nat.le_of_lt_succ j.isLt)⟩⟩

theorem spotTime (w : Path) (lo : 36 ≤ t) (hi : t+n ≤ 45) (j : Fin (2^n+1)) :
    stamp (spot w lo hi j)=t+n := by
  simp only [stamp,spot]
  omega

theorem spotSite (w : Path) (lo : 36 ≤ t) (hi : t+n ≤ 45) (j : Fin (2^n+1)) :
    pt (spot w lo hi j)=mark (w.site t) n j.val := rfl

theorem sumLayer (w : Path) (lo : 36 ≤ t) (hi : t+n ≤ 45) (g : StampKey w → ℚ) :
    (∑ u ∈ activeAt w t with stamp u=t+n,g u) =
    ∑ j : Fin (2^n+1),g (spot w lo hi j) := by
  symm
  apply sum_bij (fun j _ => spot w lo hi j)
  · intro j _
    rw [mem_filter,liveMark,spotTime,insideFrame,Nat.add_sub_cancel_left]
    exact ⟨⟨by omega,j.val,Nat.le_of_lt_succ j.isLt,rfl⟩,rfl⟩
  · intro i _ j _ e
    apply Fin.ext
    exact distinct (n:=n) (x:=w.site t) (by omega) (Nat.le_of_lt_succ i.isLt)
      (Nat.le_of_lt_succ j.isLt) (congrArg pt e)
  · intro u hu
    obtain ⟨a,b⟩ := mem_filter.mp hu
    obtain ⟨_,j,h,k⟩ := liveMark.mp a
    rw [b,Nat.add_sub_cancel_left] at h k
    exact ⟨⟨j,Nat.lt_succ_of_le h⟩,mem_univ _,stampEq _ _ ((spotTime w lo hi _).trans b.symm) k.symm⟩
  exact fun _ _ => rfl

theorem sumGuard (w : Path) (g : StampKey w → ℚ) :
    (∑ u ∈ activeAt w 44,g u) =
    (∑ j : Fin 2,g (spot (t:=44) (n:=0) w (by decide) (by decide) j)) +
    (∑ j : Fin 3,g (spot (t:=44) (n:=1) w (by decide) (by decide) j)) := by
  have e := sum_filter_add_sum_filter_not (activeAt w 44) (fun u => stamp u=44) g
  have z : ((activeAt w 44).filter fun u => ¬stamp u=44) =
      ((activeAt w 44).filter fun u => stamp u=44+1) := by
    ext u
    rw [mem_filter,mem_filter]
    refine and_congr_right fun h => ?_
    have k := (liveMark.mp h).1
    have q := stampLimit u
    omega
  rw [z] at e
  exact e.symm.trans (congrArg₂ (·+·)
    (sumLayer (t:=44) (n:=0) w (by decide) (by decide) g)
    (sumLayer (t:=44) (n:=1) w (by decide) (by decide) g))
#print axioms sumGuard
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
