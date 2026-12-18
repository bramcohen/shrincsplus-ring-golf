import Uniform2754HighSourceWindow
import Uniform2754HighSourceTargets
import Uniform2754HighSourceBundle
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def stableUntil (k : Fin 3) (r t : ℕ) (H : Ticket → Prop) :=
  ∀ x (b : Bits (min 11 (t-r))), H x →
    H (Window.rewriteBits k (t-min 11 (t-r)) x b)

theorem releasedPoint (k : Fin 3) {r t : ℕ} (hi : t≤44) (s : Site)
    (H : Ticket → Prop) (stable : stableUntil k r t H) :
    probability (fun x => H x ∧ (Event.path k x).site t=s) ≤
      probability H * ((2:ℚ)^(11-(t-r))/2048) := by
  let n := min 11 (t-r)
  have eq : t-n+n=t := by dsimp only [n];omega
  have u := Window.prefixPoint k (width:=n) (min_le_left ..)
    (a:=t-n) (by omega) s H stable
  rw [eq] at u
  refine u.trans (le_of_eq ?_)
  have g : (2:ℚ)^n * 2^(11-(t-r)) = 2048 := by
    rw [←pow_add,show n+(11-(t-r))=11 by unfold n;omega]
    norm_num
  unfold probability
  field_simp
  linear_combination - (avg fun x => Masks.ind (H x)) * g

theorem samePoint {f : FrameOf} {j : ℕ} {x : ℤ} {s t : Site}
    (a : f.atSite j s x) (b : f.atSite j t x) : s=t := by
  apply Fin.ext
  unfold FrameOf.atSite Geometry.same orient at a b
  split_ifs at a b <;> omega

theorem centerTooLate {H : Type} {w : Path} {p : Tapes H} {i j : ℕ} {u : H} {x : ℤ}
    (center : p.pos u (i+1)=w.site (i+1)) (m : (siblingFrame w i).marker p (i+1) j x u) :
    10≤j := by
  have z : (releaseFrame w i (i+1)).atSite 0 (p.pos u (i+1)) 0 := by
    rw [center]
    exact (releaseFrame w i (i+1)).zeroSite
  obtain ⟨h,b,l,t⟩ := physicalRelease le_rfl z m
  by_contra! small
  have age := releaseAge (by decide) (by decide) (by omega) b l t
  have impossible := (age.2.2 (by decide)).1
  contradiction
#print axioms releasedPoint
#print axioms centerTooLate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
