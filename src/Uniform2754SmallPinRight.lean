import Uniform2754SmallPinWindow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.PinWindow
open Contacts Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 26000
set_option Elab.async false
variable {f : FrameOf} {p a : Path} {t c h : ℕ} {z : ℤ}

theorem atBound (e : f.atSite c (a.site (t+c)) (1024+z))
    (low : 0 ≤ z) (high : z ≤ size c) (ch : c+1 ≤ h) :
    ∃ x : ℤ, f.atSite h (a.site (t+h)) x ∧ -size h ≤ x ∧ x < 2*size h := by
  induction h,ch using Nat.le_induction with
  | base =>
    obtain ⟨x,r,l,u⟩ := markerStep e (a.dir (t+c))
    rw [←Path.follows,Nat.add_assoc] at r
    refine ⟨x,r,?_⟩
    rw [size_succ]
    have := size_pos c
    omega
  | succ m hm ih =>
    obtain ⟨x,r,l,u⟩ := ih
    obtain ⟨i,il,iu,w⟩ := childAt r (a.dir (t+m))
    rw [←Path.follows,Nat.add_assoc] at w
    refine ⟨2*x+i,w,?_⟩
    rw [size_succ]
    omega

theorem siteUnique {x y : Site} (u : f.atSite h x z) (v : f.atSite h y z) : x=y := by
  apply Fin.ext
  unfold FrameOf.atSite Geometry.same orient at *
  split_ifs at u v <;> omega

theorem aligned (start : f.atSite 0 (p.site t) 1)
    (e : f.atSite c (a.site (t+c)) (1024+z)) (low : 0 ≤ z) (high : z ≤ size c)
    (ch : c+1 ≤ h) (small : h ≤ 8) (b d : Bool)
    (eq : step (a.site (t+h)) b = step (p.site (t+h)) d) :
    a.site (t+h) = p.site (t+h) := by
  obtain ⟨x,r,l,u⟩ := atBound e low high ch
  obtain ⟨y,s,m,n⟩ := branch (t:=t) (c:=0) start (Nat.zero_le h)
  simp only [Nat.sub_zero,mul_one] at m n
  obtain ⟨i,il,iu,v⟩ := childAt r b
  obtain ⟨j,jl,ju,w⟩ := childAt s d
  rw [eq] at v
  have lim : size h ≤ 256 := (size_mono small).trans (by decide)
  unfold FrameOf.atSite Geometry.same at v w
  have xy : x=y := by
    rcases lt_trichotomy x y with a|a|a
    · exact False.elim (different (show 2*x+i < 2*y+j by omega) (by omega) (v.symm.trans w))
    · exact a
    · exact False.elim (different (show 2*y+j < 2*x+i by omega) (by omega) (w.symm.trans v))
  rw [xy] at r
  exact siteUnique r s

theorem fullRun (start : f.atSite 0 (p.site t) 1)
    (e : f.atSite c (a.site (t+c)) (1024+z)) (low : 0 ≤ z) (high : z ≤ size c)
    (small : h ≤ 8) (b d : Bool)
    (eq : step (a.site (t+h)) b = step (p.site (t+h)) d) :
    ∀ i, c < i → i ≤ h → a.site (t+i) = p.site (t+i) := by
  induction h generalizing b d with
  | zero => intro i hi hu; omega
  | succ m ih =>
    intro i hi hu
    have r := aligned start e low high (by omega) small b d eq
    by_cases last : i=m+1
    · rwa [last]
    rw [←Nat.add_assoc,a.follows,p.follows] at r
    exact ih (by omega) _ _ r i hi (by omega)
#print axioms fullRun
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.PinWindow
