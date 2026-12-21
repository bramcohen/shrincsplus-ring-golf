import Uniform2754OrderedSurvivors
import Uniform2754OrderedContinuingPacket
import Uniform2754ChainOrderedProofRoles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial PhysicalRanks Reentry.Paired

namespace Continuing
variable {s : ℕ}

namespace Survival
variable {p : Fin 44} {d g l : ℕ}

variable {i : ℕ} {a w : Path}

def depth (l i : ℕ) := min l (i+1)

def target (w : Path) (d l i : ℕ) :=
  if i < l then Sibling w (d+i) else w.site (d+l)

def piece (a w : Path) (d l i : ℕ) :=
  a.site (d+depth l i) = target w d l i

theorem existsPiece (a w : Path) (d l : ℕ) (start : a.site d = w.site d) :
    ∃ i ∈ Iic l, piece a w d l i := by
  induction l with
  | zero =>
    exact ⟨0,mem_Iic.mpr le_rfl,by simpa [piece,depth,target] using start⟩
  | succ l ih =>
    obtain ⟨i,hi,old⟩ := ih
    have b := mem_Iic.mp hi
    rcases lt_or_eq_of_le b with lt|rfl
    · exact ⟨i,mem_Iic.mpr (by omega),by
        simpa only [piece,depth,target,if_pos lt,if_pos (show i < l+1 by omega),
          min_eq_right (show i+1 ≤ l by omega),min_eq_right (show i+1 ≤ l+1 by omega)] using old⟩
    have site : a.site (d+i) = w.site (d+i) := by simpa [piece,depth,target] using old
    by_cases h : a.dir (d+i) = w.dir (d+i)
    · refine ⟨i+1,mem_Iic.mpr le_rfl,?_⟩
      simp only [piece,depth,target,lt_self_iff_false,if_false,min_eq_left (by omega : i+1 ≤ i+1+1)]
      rw [←Nat.add_assoc,Path.follows,Path.follows,site,h]
    have flip : a.dir (d+i) = !(w.dir (d+i)) := by
      cases v : w.dir (d+i) <;> cases u : a.dir (d+i) <;> simp_all
    refine ⟨i,mem_Iic.mpr (by omega),?_⟩
    simp only [piece,depth,target,min_self,if_pos (by omega : i < i+1)]
    rw [←Nat.add_assoc,Path.follows,site,flip]
    rfl

theorem pieceSparse {X : Type} (p : X → Path) {U V : Finset X} {M : ℚ}
    (sp : Sparse p blank U d M) (sub : V ⊆ U) (start : ∀ y ∈ V,(p y).site d=w.site d)
    (short : l ≤ 3) (top : d+l ≤ 44) (sel : ∀ y ∈ V,piece (p y) w d l i) :
    Sparse p blank V (d+depth l i) (M/2^depth l i) := by
  refine survivors _ sp sub (fun a ha b hb => (start a ha).trans (start b hb).symm)
    (fun a ha b hb => ?_) (by unfold depth;omega) (by unfold depth;omega)
  rw [show (p a).site _ = target w d l i from sel a ha]
  exact (show (p b).site _ = target w d l i from sel b hb).symm

#print axioms existsPiece
#print axioms pieceSparse
end Survival
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
