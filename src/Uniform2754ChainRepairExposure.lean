import Uniform2754ChainRepairRewind
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins
variable {u t : ℕ}
def lit (c : Site) (s : ℕ) (a : Contacts.Path) (u : ℕ) :=
  s≤u ∧ u≤ s+9 ∧ ((u=s ∧ a.site s=c) ∨
    ∃ x, (FrameOf.mk c false).marker (unitTape a) s (u-s) x ())

theorem centerDark {c : Site} {h : ℕ} (m : h ≤ 9)
    (e : a.site s=c) {x : ℤ} (p : (FrameOf.mk c false).marker (unitTape a) s h x ()) : False := by
  obtain ⟨y,y0,yl,q⟩ := tapeReach a.site a.dir a.follows s h
  rw [e] at q
  obtain ⟨l,b,r⟩ := p
  change (FrameOf.mk c false).atSite h (a.site (s+h)) (1024+x) at r
  simp only [FrameOf.atSite,Geometry.same,Geometry.orient,Bool.false_eq_true,if_false] at r q
  have g : size h ≤ 512 := (size_mono m).trans (by decide)
  omega

theorem lit.unique {c : Site} (h : lit c s a u) (m : lit c s a t) : u=t := by
  obtain ⟨l,b,p|⟨x,p⟩⟩ := h <;> obtain ⟨j,k,r|⟨y,r⟩⟩ := m
  · exact p.1.trans r.1.symm
  · exact (centerDark (by omega) p.2 r).elim
  · exact (centerDark (by omega) r.2 p).elim
  have g := (FrameOf.oneMark p r (by omega) (by omega)).1
  omega

theorem affine (z : Site) (l : B≤ s) (m : s≤u) (x y : Site) :
    Geometry.same (((normal z B u x).val:ℤ) - size (u-s) * (normal z B s y).val)
      ((x.val:ℤ) - size (u-s) * y.val) := by
  have val (u) (x : Site) : ((normal z B u x).val:ℤ) =
      ((x.val:ℤ) - size (u-B)*z.val)%2049 := by
    simp only [normal,siteAt]
    omega
  rw [val,val]
  unfold Geometry.same
  rw [Int.sub_emod,Int.mul_emod,Int.emod_emod,Int.emod_emod,←Int.mul_emod,←Int.sub_emod,
    show u-B=(u-s)+(s-B) by omega,size_add]
  congr 1
  ring

theorem normalized {a' : Contacts.Path} {z : Site} (h : exposedAt s w a u)
    (l : B≤ s) (m : u≤ s+9) (g : a'.site u=normal z B u (a.site u)) :
    lit (normal z B s (w.site s)) s a' u := by
  refine ⟨h.1,m,?_⟩
  rcases h.2.2 with ⟨rfl,e⟩|⟨p,⟨v,j,b,c⟩,t⟩
  · exact Or.inl ⟨rfl,by rwa [g,normalEq]⟩
  have eq := affine z l h.1 (a.site u) (w.site s)
  have make (x : ℤ) (l : 0≤x) (m : x≤ size (u-s))
      (e : Geometry.same ((a.site u).val - size (u-s)*(w.site s).val) (1024+x)) :
      ∃ x, (FrameOf.mk (normal z B s (w.site s)) false).marker (unitTape a') s (u-s) x () := by
    refine ⟨x,l,m,?_⟩
    change (FrameOf.mk _ false).atSite _ (a'.site (s+(u-s))) _
    rw [Nat.add_sub_of_le h.1,g]
    exact Eq.trans eq e
  apply Or.inr
  rcases t with t|t <;> unfold Geometry.same at c t
  · exact make v j (by omega) (by unfold Geometry.same;omega)
  exact make (v+1) (by omega) (by omega) (by unfold Geometry.same;omega)
#print axioms normalized
#print axioms lit.unique
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

