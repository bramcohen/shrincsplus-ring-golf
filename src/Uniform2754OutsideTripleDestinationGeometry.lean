import Alias29ContactsFill
import Alias29PinPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
open Finset Contacts PhysicalRanks
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 11000

/-- A signed offset at the start of the remaining n free directions. -/
def Offset (a w : Path) (t : ℕ) (d : ℤ) :=
  Geometry.same d (((a.site t).val:ℤ)-(w.site t).val)

theorem gap44 {a w : Path} {t : ℕ} {d : ℤ} (ht : t ≤ 44) (e : Offset a w t d) :
    Geometry.gap d (44-t) (((a.site 44).val:ℤ)-(w.site 44).val) := by
  have h := tapeGap (tapeReach a.site a.dir a.follows t (44-t))
    (tapeReach w.site w.dir w.follows t (44-t))
  rw [Nat.add_sub_of_le ht] at h
  obtain ⟨u,v,i,j,l,m,r⟩ := h
  refine ⟨u,v,i,j,l,m,?_⟩
  unfold Offset Geometry.same at e
  unfold Geometry.same at r ⊢
  rw [Int.sub_emod,Int.add_emod,Int.mul_emod,e,←Int.mul_emod,←Int.add_emod,←Int.sub_emod]
  exact r

theorem oldEnough {a w : Path} {t : ℕ} {d : ℤ} (ht : t ≤ 44) (e : Offset a w t d)
    (lo : -2 ≤ d) (hi : d ≤ 2) (hit : a.site 44 ∈ regions (w.site 44)) :
    8 ≤ 44-t := by
  by_contra! h
  obtain ⟨y,b,p,q,_,_⟩ := gapBound (gap44 ht e) lo hi
  have l := size_mono (show 44-t ≤ 7 by omega)
  change _ ≤ 128 at l
  have z := supportSeparated (nearby hit) b (by omega) (by omega)
  have sameSite : a.site 44=w.site 44 := by
    apply Fin.ext
    unfold Geometry.same at b
    omega
  rw [sameSite] at hit
  exact (regionEnd _).1 hit

theorem side {a w : Path} {t : ℕ} {d : ℤ} (ht : t ≤ 44) (e : Offset a w t d)
    (lo : -2 ≤ d) (hi : d ≤ 2) (hit : a.site 44 ∈ regions (w.site 44))
    (young : 44-t=8) :
    (0 < d ∧ (a.site 44=w.site 44+512 ∨ a.site 44=w.site 44+513)) ∨
      (d < 0 ∧ (a.site 44=w.site 44+1536 ∨ a.site 44=w.site 44+1537)) := by
  have g := gap44 ht e
  rw [young] at g
  obtain ⟨u,v,i,j,l,m,r⟩ := g
  change _ < 256 at j m
  change Geometry.same (256*d+u-v) _ at r
  have unroll (z : ℤ) (a1 : -1024 ≤ z) (a2 : z ≤ 1024)
      (he : Geometry.same z (((a.site 44).val:ℤ)-(w.site 44).val)) : 256*d+u-v=z := by
    have h : Geometry.same (256*d+u-v) z := Eq.trans r (Eq.symm he)
    rcases lt_trichotomy (256*d+u-v) z with l|eq|l
    · exact False.elim (different l (by omega) h)
    · exact eq
    exact False.elim (different l (by omega) (Eq.symm h))
  obtain ⟨s,b,f⟩ := mem_image.mp hit
  simp only [shifts,mem_insert,mem_singleton] at b
  rcases b with rfl|rfl|rfl|rfl|rfl|rfl
  · have eq := unroll (512) (by decide) (by decide) (by
      rw [←f];unfold Geometry.same;rw [Fin.val_add];norm_num)
    exact Or.inl ⟨by omega,Or.inl f.symm⟩
  · have eq := unroll (-512) (by decide) (by decide) (by
      rw [←f];unfold Geometry.same;rw [Fin.val_add];norm_num)
    exact Or.inr ⟨by omega,Or.inr f.symm⟩
  · have eq := unroll (513) (by decide) (by decide) (by
      rw [←f];unfold Geometry.same;rw [Fin.val_add];norm_num)
    exact Or.inl ⟨by omega,Or.inr f.symm⟩
  · have eq := unroll (-513) (by decide) (by decide) (by
      rw [←f];unfold Geometry.same;rw [Fin.val_add];norm_num)
    exact Or.inr ⟨by omega,Or.inl f.symm⟩
  · have eq := unroll (1024) (by decide) (by decide) (by
      rw [←f];unfold Geometry.same;rw [Fin.val_add];norm_num)
    omega
  · have eq := unroll (-1024) (by decide) (by decide) (by
      rw [←f];unfold Geometry.same;rw [Fin.val_add];norm_num)
    omega

theorem sameOffset {a b w : Path} {t : ℕ} {d : ℤ}
    (x : Offset a w t d) (y : Offset b w t d) : a.site t = b.site t := by
  apply Fin.ext
  unfold Offset Geometry.same at x y
  omega

theorem siteCost {n i : ℕ} (h : i ≤ n) (small : i ≤ 11) :
    Partial.siteRate n ≤ 1/2^i := by
  rw [Partial.siteRate,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast ceilingPower h small

#print axioms oldEnough
#print axioms side
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
