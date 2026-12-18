import Uniform2754ChainRepairFiber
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
variable {t i j n : ℕ} {z : Site} {a' w' : Contacts.Path}

def copies (a a' : Contacts.Path) (z : Site) (B t : ℕ) :=
  a'.site t=normal z B t (a.site t) ∧ a'.dir t=a.dir t

theorem copies.event (l : B≤t) (p : copies a a' z B t) (h : copies w w' z B t) :
    Reentry.event a' w' t=Reentry.event a w t := by
  rw [Reentry.event,p.1,p.2,h.1,h.2]
  simp only [Reentry.event,emit,←normalStep z l,normalEq]

theorem copies.sibling (l : B≤t) (h : copies w w' z B t) :
    Sibling w' t=normal z B (t+1) (Sibling w t) := by
  rw [Sibling,Sibling,h.1,h.2,normalStep z l]

theorem copies.siteRelative (l : B≤ i) (h : copies w w' z B i)
    (r : a'.site (i+1+j) = normal z B (i+1+j) (a.site (i+1+j))) (x : ℤ) :
    (frame w' i).atSite j (a'.site (i+1+j)) x ↔ (frame w i).atSite j (a.site (i+1+j)) x := by
  have u := affine (B:=B) (s:=i+1) (u:=i+1+j) z (by omega) (by omega)
    (a.site (i+1+j)) (Sibling w i)
  rw [Nat.add_sub_cancel_left] at u
  have aux (b : Bool) (p q y t : Site)
      (m : Geometry.same ((p.val:ℤ) - size j*y.val) ((q.val:ℤ)-size j*t.val)) :
      Geometry.same (Geometry.orient b y.val p.val j) x ↔
        Geometry.same (Geometry.orient b t.val q.val j) x := by
    cases b <;> simp only [Geometry.orient,Geometry.same,Bool.false_eq_true,if_false,if_true] at * <;> omega
  simp only [frame,FrameOf.atSite,h.sibling l,h.2,r]
  exact aux _ _ _ _ _ u

theorem copies.group (l : B≤ i) (h : copies w w' z B i)
    (r : a'.site (i+1+j) = normal z B (i+1+j) (a.site (i+1+j)))
    (g : inGroup a w i 8 j n) : inGroup a' w' i 8 j n := by
  obtain ⟨x,m,v⟩ := g
  refine ⟨x,m,FrameOf.siteUnique ?_ (atTarget _ _ _)⟩
  rw [h.siteRelative l r,v]
  exact atTarget _ _ _

variable {v : Role} {r : Draw n} {c : Tape}
theorem followsRole (y : tracks k z B v x) (a : exposes v.bits c ≠ 0)
    (lo : B+v.lag≤t) (hi : t<46) :
    copies (Event.path k x) (simulated B c v) z B t :=
  ⟨siteSame y a lo hi.le,turnSame y a lo hi⟩

theorem followsTarget (k : Fin 3) (g : exposes (readBits x B (46-B)) r.1 ≠ 0)
    (lo : B≤t) (hi : t<46) :
    copies (Event.path k x) (target B r) ((Event.path k x).site B) B t :=
  followsRole (targetTracks k x (lo.trans hi.le)) g lo hi
#print axioms copies.group
#print axioms followsTarget
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

