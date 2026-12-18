import Uniform2754SmallPinConflict
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.PinWindow
open Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 26000
set_option Elab.async false
variable {f : FrameOf} {p a : Contacts.Path} {t h : ℕ}
def relative (p : Contacts.Path) (t : ℕ) : FrameOf := ⟨Sibling p t,!(p.dir t)⟩

theorem refStart (p : Contacts.Path) (t : ℕ) :
    (relative p t).atSite 0 (p.site (t+1)) 1 := by
  rw [Path.follows]
  simp only [FrameOf.atSite,relative,Sibling,orient,size,pow_zero,one_mul,Geometry.same]
  cases e : p.dir t <;> simp [step]

theorem nearStart (use : Pair (a.site t) (Sibling p t)) :
    ∃ z : ℤ, (relative p t).atSite 0 (a.site (t+1)) z ∧ -1 ≤ z ∧ z ≤ 1 := by
  obtain ⟨b,hb⟩ : ∃ b, step (a.site t) b = Sibling p t :=
    by rcases use with e|e; exact ⟨false,e.symm⟩;exact ⟨true,e.symm⟩
  let g := relative p t
  let y := orient g.reverse g.site.val (a.site t).val 0
  have base : g.atSite 0 (a.site t) y := rfl
  have c : g.atSite 0 (step (a.site t) b) 0 := by rw [hb];exact g.zeroSite
  rw [Path.follows]
  refine ⟨if g.reverse then (b.toNat:ℤ)-(a.dir t).toNat else (a.dir t).toNat-b.toNat,?_,?_⟩
  · change g.atSite 0 _ _
    unfold FrameOf.atSite Geometry.same orient at c ⊢
    simp only [size,pow_zero,one_mul,step] at c ⊢
    split_ifs at c ⊢ <;> omega
  · have bit (d : Bool) : d.toNat ≤ 1 := by cases d <;> decide
    have := bit b
    have := bit (a.dir t)
    split <;> omega

theorem backward (use : Pair (a.site t) (Sibling p t)) (small : h ≤ 8)
    (hit : CanUse p a (t+1) h) :
    a.site (t+1+h) = p.site (t+1+h) := by
  obtain ⟨b,d,eq⟩ := hit
  obtain ⟨z,w,zl,zu⟩ := nearStart use
  obtain ⟨x,r,l,u⟩ := branch (t:=t+1) (c:=0) w (Nat.zero_le h)
  obtain ⟨y,s,m,n⟩ := branch (t:=t+1) (c:=0) (refStart p t) (Nat.zero_le h)
  simp only [Nat.sub_zero,mul_one] at l u m n
  have lim : size h ≤ 256 := (size_mono small).trans (by decide)
  have lb : -size h ≤ x := by have := size_pos h;nlinarith
  have ub : x < 2*size h := by have := size_pos h;nlinarith
  obtain ⟨i,il,iu,v⟩ := childAt r b
  obtain ⟨j,jl,ju,w'⟩ := childAt s d
  rw [eq] at v
  unfold FrameOf.atSite Geometry.same at v w'
  have xy : x=y := by
    rcases lt_trichotomy x y with e|e|e
    · exact False.elim (different (show 2*x+i < 2*y+j by omega) (by omega) (v.symm.trans w'))
    · exact e
    · exact False.elim (different (show 2*y+j < 2*x+i by omega) (by omega) (w'.symm.trans v))
  rw [xy] at r
  exact siteUnique r s

theorem repeatHit (use : Pair (a.site t) (Sibling p t)) (small : h ≤ 8)
    (hit : CanUse p a (t+1) h) :
    a.site t = p.site t ∧ ∀ i ≤ h, a.site (t+1+i) = p.site (t+1+i) := by
  have run : ∀ i ≤ h, a.site (t+1+i) = p.site (t+1+i) := by
    induction h with
    | zero =>
      intro i hi
      have : i=0 := by omega
      subst i
      exact backward use small hit
    | succ m ih =>
      have w := backward use small hit
      intro i hi
      by_cases e : i=m+1
      · rwa [e]
      rw [←Nat.add_assoc,a.follows,p.follows] at w
      exact ih (by omega) ⟨_,_,w⟩ i (by omega)
  have w := run 0 (Nat.zero_le h)
  rw [Nat.add_zero,a.follows,p.follows] at w
  exact ⟨pairParent (b:=p.dir t) (by rw [←w]; exact pairStep _ _) use,run⟩
#print axioms repeatHit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.PinWindow
