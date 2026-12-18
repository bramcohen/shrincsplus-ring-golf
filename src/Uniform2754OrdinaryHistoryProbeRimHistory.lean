import Uniform2754OrdinaryHistoryProbeRimUpdate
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

def stopped (R : Finset Probe) (w : Path) (n : ℕ) (y : Site) :=
  ∃ k ys,Probe.later k ys ∈ R ∧ k < n ∧ trace ys (k+1) (Sibling w k) n=y

def reached (R : Finset Probe) (w : Path) (t : ℕ) (U : Span) :=
  ∀ n,t+n ≤ 45 → ∀ j ≤ 2^n,
    (stopped R w (t+n) (mark (w.site t) n j) ↔ flagged U (w.site t) n (mark (w.site t) n j))

theorem beginAt (w : Path) : reached ∅ w 36 (fun _ => 0) := by
  intro n _ j _
  simp [stopped,flagged]

theorem addTree (w : Path) (R : Finset Probe) (X : Leaves) (t n : ℕ) (y : Site) :
    stopped (R ∪ Seam.Tree.family t (Seam.Tree.paths X)) w (t+1+n) y ↔
      stopped R w (t+1+n) y ∨ visits X (t+1) (Sibling w t) n y := by
  constructor
  · rintro ⟨u,ys,h,g,m⟩
    rcases mem_union.mp h with h|h
    · exact Or.inl ⟨u,ys,h,g,m⟩
    obtain ⟨zs,hz,q⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Probe.later.inj q
    exact Or.inr ⟨_,hz,m⟩
  rintro (⟨u,ys,h,g,m⟩|⟨ys,h,g⟩)
  · exact ⟨u,ys,mem_union_left _ h,g,m⟩
  exact ⟨t,ys,mem_union_right _ (mem_image_of_mem _ h),by omega,g⟩

theorem carry (lo : 36 ≤ t) (h : reached R w t U)
    (hx : X ∈ Seam.Tree.all (45-t)) :
    reached (R ∪ family t (Seam.Tree.paths X)) w (t+1) (updateSpan U (w.dir t) X) := by
  intro n k i q
  rw [addTree,w.follows]
  have m := h (n+1) (by omega) (offset n (w.dir t)+i)
    (by have := smallOffset n (w.dir t);rw [pow_succ];omega)
  rw [show t+(n+1)=t+1+n by omega,←above] at m
  rw [m]
  exact keepStep U X _ _ (by omega) q (fun ys hy => by
    rw [(memWords _ _).mp (Seam.Tree.selected hx hy)]
    omega)
#print axioms carry
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
