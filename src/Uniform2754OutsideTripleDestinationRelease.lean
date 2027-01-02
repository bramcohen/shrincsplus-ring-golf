import Alias29ContactsFill
import Alias29PinPrice
import Uniform2754OutsideTripleDestinationTransfer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
noncomputable section
open Finset Contacts PhysicalRanks
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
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
end
noncomputable section
open Finset Contacts PhysicalRanks
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

/-- n free turns before time 44. Only departures in word 8 need the higher tariff. -/
def tariff (n : ℕ) : ℚ := if 8 ≤ n ∧ n < 12 then 4/2048 else 1/2048
def tilt (n : ℕ) (d : ℤ) : ℚ := if n=8 then (if 0<d then 4/2048 else -(4/2048)) else 0

theorem tariffPos (n : ℕ) : 0 ≤ tariff n := by unfold tariff; split <;> norm_num

theorem positive (x s : Site) (n : ℕ) (d : ℤ) :
    0 ≤ tariff n + shift x (tilt n d) s := by
  by_cases e : n=8
  · subst n
    rcases eq_or_ne s (x+512) with e|e
    · subst s; simp +decide [shift,tilt,tariff] <;> (try split_ifs) <;> norm_num
    rcases eq_or_ne s (x+513) with f|f
    · subst s; simp +decide [shift,tilt,tariff] <;> (try split_ifs) <;> norm_num
    rcases eq_or_ne s (x+1536) with g|g
    · subst s; simp +decide [shift,tilt,tariff] <;> (try split_ifs) <;> norm_num
    rcases eq_or_ne s (x+1537) with k|k
    · subst s; simp +decide [shift,tilt,tariff] <;> (try split_ifs) <;> norm_num
    simp [shift,e,f,g,k,tariff] <;> norm_num
  simpa [tilt,e,shift] using tariffPos n

theorem rateBound {a w : Path} {t : ℕ} {d : ℤ} (ht : t ≤ 44) (e : Offset a w t d)
    (lo : -2 ≤ d) (hi : d ≤ 2) (hit : a.site 44 ∈ regions (w.site 44)) :
    Partial.siteRate (44-t) ≤ tariff (44-t) + shift (w.site 44) (tilt (44-t) d) (a.site 44) := by
  have h := oldEnough ht e lo hi hit
  by_cases k : 44-t=8
  · have cap := siteCost (show 8 ≤ 8 by decide) (by decide)
    rw [k]
    apply cap.trans
    rcases side ht e lo hi hit k with ⟨pos,b|b⟩|⟨neg,b|b⟩ <;>
      rw [b] <;> simp +decide [shift,tilt,tariff] <;> (try split_ifs) <;> first | omega | norm_num
  simp only [tilt,if_neg k,shift,ite_self,add_zero,sub_zero]
  unfold tariff
  split
  · exact (siteCost (show 9 ≤ 44-t by omega) (by decide)).trans (by norm_num)
  · exact (siteCost (show 11 ≤ 44-t by omega) (by decide)).trans (by norm_num)

variable {X : Type} {p : X → Path} {S : Finset X} {M : ℚ} {w : Path}

theorem Quote.released {t : ℕ} {d : ℤ} (ht : t ≤ 44) (lo : -2 ≤ d) (hi : d ≤ 2)
    (old : Sparse p blank S t M) (loc : ∀ x ∈ S, Offset (p x) w t d)
    (off : ∀ x ∈ S, (p x).site 44 ≠ w.site 44) :
    Quote p S (w.site 44) M 0 (tariff (44-t)) (tilt (44-t) d) := by
  refine ⟨sparseCount old,?_,?_,by unfold tariff; split <;> norm_num⟩
  · have z : countSite p S (w.site 44)=0 := by
      rw [countSite,card_eq_zero,eq_empty_iff_forall_notMem]
      intro y hy
      exact off y (mem_filter.mp hy).1 (mem_filter.mp hy).2
    simp [z]
  intro s hs
  let T := S.filter fun x => (p x).site 44=s
  change (T.card:ℚ) ≤ _
  have nn := sparseNonneg _ old
  rcases T.eq_empty_or_nonempty with f|⟨x,hx⟩
  · rw [f,card_empty,Nat.cast_zero]
    exact mul_nonneg nn (positive ..)
  have f := (mem_filter.mp hx).2
  have hx' := (mem_filter.mp hx).1
  have sub : T ⊆ S := filter_subset ..
  have h := Partial.pin old sub ht le_rfl
    (fun y hy => sameOffset (loc y (sub hy)) (loc x hx'))
    (fun y hy => (mem_filter.mp hy).2)
  refine (sparseCount h).trans (mul_le_mul_of_nonneg_left ?_ nn)
  rw [←f] at hs ⊢
  exact rateBound ht (loc x hx') lo hi hs
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
