import Uniform2754SmallPinWindow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.PinWindow
open Contacts Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 26000
set_option Elab.async false
variable {f : FrameOf} {p a : Path} {t c h : ℕ} {z : ℤ}

theorem lowChild (e : f.atSite c (a.site (t+c)) (1024+z))
    (sz : 0 ≤ z) (lt : z < size c) (ch : c ≤ h) (b : Bool) :
    ∃ v : ℤ, f.atSite (h+1) (step (a.site (t+h)) b) v ∧
      -size h ≤ v ∧ v < size (h+1) := by
  induction h,ch using Nat.le_induction generalizing b with
  | base =>
    obtain ⟨v,g,l,u⟩ := markerStep e b
    rw [size_succ]
    exact ⟨v,g,by have := size_pos c;omega,by omega⟩
  | succ m hm ih =>
    obtain ⟨v,g,l,u⟩ := ih (a.dir (t+m))
    rw [←Path.follows,Nat.add_assoc] at g
    obtain ⟨i,il,iu,w⟩ := childAt g b
    refine ⟨2*v+i,w,?_⟩
    rw [size_succ (m+1),size_succ m]
    rw [size_succ m] at u
    constructor <;> omega

theorem noChannel (start : f.atSite 0 (p.site t) 1)
    (e : f.atSite c (a.site (t+c)) (1024+z)) (sz : 0 ≤ z) (lt : z < size c)
    (ch : c ≤ h) (small : h ≤ 8) (b d : Bool) :
    step (a.site (t+h)) b ≠ step (p.site (t+h)) d := by
  intro eq
  obtain ⟨x,v,l,u⟩ := lowChild e sz lt ch b
  obtain ⟨y,w,m,n⟩ := ordinary start h d
  rw [eq] at v
  have limit : size h ≤ 256 := (size_mono small).trans (by decide)
  have fail := different (u.trans_le m) (by rw [size_succ] at n;omega)
  unfold FrameOf.atSite Geometry.same at v w
  exact fail (v.symm.trans w)

theorem prior (start : f.atSite 0 (p.site t) 1)
    (e : f.atSite 1 (a.site (t+1)) (1024+z)) (l : 0 ≤ z) (u : z ≤ 2)
    (b d : Bool) : step (a.site t) b ≠ step (p.site t) d := by
  intro eq
  obtain ⟨x,v,m,n⟩ := ordinary start 0 d
  have u1 : 2 ≤ x := m
  have u2 : x < 4 := n
  rw [Path.follows] at e
  rw [Nat.add_zero t,←eq] at v
  let y := orient f.reverse f.site.val (a.site t).val 0
  have base : f.atSite 0 (a.site t) y := rfl
  obtain ⟨i,li,ui,h1⟩ := childAt base b
  obtain ⟨j,lj,uj,h2⟩ := childAt base (a.dir t)
  unfold FrameOf.atSite Geometry.same at h1 h2 v e
  have r1 : Int.ModEq 2049 (2*y+i) x := h1.symm.trans v
  have r2 : Int.ModEq 2049 (2*y+j) (1024+z) := h2.symm.trans e
  have D := r2.sub r1
  rw [show 2*y+j-(2*y+i)=j-i by ring] at D
  exact different (show j-i<1024+z-x by omega) (by omega) D
#print axioms noChannel
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.PinWindow
