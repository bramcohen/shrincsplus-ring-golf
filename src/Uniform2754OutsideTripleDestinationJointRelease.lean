import Uniform2754OutsideTripleDestinationJointTransfer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
open Finset Contacts PhysicalRanks
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

theorem jointOld {a w : Path} {t : ℕ} {d : ℤ} (ht : t ≤ 44) (e : Offset a w t d)
    (lo : -2 ≤ d) (hi : d ≤ 2)
    (hit : a.site 44 ∈ stencil (w.site 44) (Sibling w 43)) :
    8 ≤ 44-t := by
  obtain ⟨ha,hm⟩ := mem_sdiff.mp hit
  rcases mem_union.mp ha with h|h
  · exact oldEnough ht e lo hi h
  by_contra! young
  obtain ⟨z,b,p,q,_,_⟩ := gapBound (gap44 ht e) lo hi
  have l := size_mono (show 44-t ≤ 7 by omega)
  change _ ≤ 128 at l
  have m : Geometry.same (Sibling w 43).val ((w.site 44).val + (1:ℤ)-2*(w.dir 43).toNat) := by
    rw [show 44=43+1 by decide,w.follows];unfold Sibling
    cases c : w.dir 43 <;> simp [Geometry.same,step]
    omega
  have j : Geometry.same (z-1+2*(w.dir 43).toNat)
      (((a.site 44).val:ℤ)-(Sibling w 43).val) := by
    unfold Geometry.same at b m ⊢;omega
  have v : (w.dir 43).toNat ≤ 1 := by cases w.dir 43 <;> decide
  have z0 := supportSeparated (nearby h) j (by omega) (by omega)
  have sy : a.site 44 = Sibling w 43 := by
    apply Fin.ext
    unfold Geometry.same at j
    omega
  exact hm (by simp [sy])

def jointTariff (n : ℕ) : ℚ := if 8 ≤ n ∧ n < 12 then 8/2048 else 1/2048
def jointBeta (g : Stage) : ℚ := if g.live then 0 else if middle g then 8/2048 else 1/2048

variable {X : Type} {u : ℕ} {p : X → Path} {key : X → Fin u} {w : Path}
  {S : Finset X} {M : ℚ} {g : Stage}

theorem JointQuote.released {t : ℕ} {d : ℤ} (ht : t ≤ 44) (lo : -2 ≤ d) (hi : d ≤ 2)
    (old : Sparse p blank S t M) (loc : ∀ x ∈ S, Offset (p x) w t d)
    (off : ∀ x ∈ S, (p x).site 44 ≠ w.site 44)
    (no : ∀ x ∈ S, (p x).site 44 ≠ Sibling w 43) :
    JointQuote p S (w.site 44) (Sibling w 43) M 0 (jointTariff (44-t)) := by
  have pos : 0 ≤ jointTariff (44-t) := by unfold jointTariff; split <;> norm_num
  refine ⟨sparseCount old,(Quote.released ht lo hi old loc off).center,no,?_,le_rfl,pos,
    by unfold jointTariff;split <;> norm_num⟩
  intro s hs
  let T := S.filter fun x => (p x).site 44=s
  change (T.card:ℚ) ≤ _
  have nn := sparseNonneg _ old
  rcases T.eq_empty_or_nonempty with f|⟨x,hx⟩
  · rw [f,card_empty,Nat.cast_zero];exact mul_nonneg nn pos
  have f := (mem_filter.mp hx).2
  have hx' := (mem_filter.mp hx).1
  have sub : T ⊆ S := filter_subset ..
  have h := Partial.pin old sub ht le_rfl
    (fun y hy => sameOffset (loc y (sub hy)) (loc x hx'))
    (fun y hy => (mem_filter.mp hy).2)
  refine (sparseCount h).trans (mul_le_mul_of_nonneg_left ?_ nn)
  rw [←f] at hs
  have ho := jointOld ht (loc x hx') lo hi hs
  unfold jointTariff
  split
  · exact (siteCost ho (by decide)).trans (by norm_num)
  · exact (siteCost (show 11 ≤ 44-t by omega) (by decide)).trans (by norm_num)

theorem jointHistoryQuote (hu : Width u) (hw : (w.site 0).val < u)
    (h : History p key w S 11 M g)
    (no : ∀ x ∈ S, (p x).site 44 ≠ Sibling w 43) :
    JointQuote p S (w.site 44) (Sibling w 43) M (alpha g) (jointBeta g) := by
  have mass := totalHistory hu hw h
  have center := (historyQuote hu hw h).center
  cases g with
  | centered =>
    change JointQuote p S (w.site 44) (Sibling w 43) M 1 0
    refine ⟨mass,center,no,?_,by norm_num,le_rfl,by norm_num⟩
    intro s hs
    have n : s ≠ w.site 44 := fun eq => (mem_sdiff.mp hs).2 (by simp [eq])
    have z : countSite p S s=0 := by
      rw [countSite,card_eq_zero,eq_empty_iff_forall_notMem]
      intro i hi
      exact n ((mem_filter.mp hi).2.symm.trans ((h.1 i (mem_filter.mp hi).1).mpr rfl))
    simp [z]
  | pending =>
    have bp : jointBeta .pending = 1/2048 := by
      rw [jointBeta,if_neg (by decide),if_neg (show ¬ middle .pending from id)]
    rw [bp]
    change JointQuote p S (w.site 44) (Sibling w 43) M 0 (1/2048)
    refine ⟨mass,center,no,?_,le_rfl,by norm_num,by norm_num⟩
    intro r _
    let T := S.filter fun x => (p x).site 44=r
    have sub : T ⊆ S := filter_subset ..
    have same (y) (hy : y ∈ T) : (p y).site 44=r := (mem_filter.mp hy).2
    have nz := (Nat.cast_nonneg _).trans mass
    change (T.card:ℚ) ≤ _
    let F := firstFiber u 44 (w.site 0).val r.val
    have k := tailCount h.2.1 sub (fun y => (key y,read (p y) 0 44)) F (by
      intro y hy
      obtain ⟨e,h⟩ := h.2.2 y (sub hy)
      refine mem_filter.mpr ⟨mem_univ _,fun g => e (Fin.ext (h.trans g)),?_⟩
      have q := position (p y) 0 44
      rw [zero_add,same y hy,h] at q
      exact q.symm) (fun _ _ _ _ e => Prod.mk.inj e)
    have f : (F.card:ℚ)*2048 ≤ ((u-1:ℕ):ℚ)*2^44 := by exact_mod_cast initialGuard hu hw r.isLt
    have z : 0 < ((u-1:ℕ):ℚ) := by rcases hu with rfl|rfl|rfl <;> norm_num
    refine le_of_mul_le_mul_right (k.trans ?_) (show (0:ℚ) < 2^(44-0) by positivity)
    field_simp
    rw [Nat.sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left f nz]
  | released a i wide mark =>
    have less := h.2.2.1
    have fin := h.2.2.2.1
    let t := 4*a+i
    have ht : t+1 ≤ 44 := by dsimp [t];omega
    have htier : jointBeta (.released a i wide mark) = jointTariff (44-(t+1)) := by
      have equiv : 8 ≤ 44-(t+1) ∧ 44-(t+1)<12 ↔ a=8 := by dsimp [t];omega
      rw [jointBeta,if_neg (by change ¬ false=true; decide),jointTariff]
      by_cases e : a=8
      · rw [if_pos (show middle (.released a i wide mark) from e),if_pos (equiv.mpr e)]
      rw [if_neg (show ¬middle (.released a i wide mark) from e),if_neg (mt equiv.mp e)]
    rw [htier]
    have c : 1 ≤ (credit wide mark:ℚ) := by exact_mod_cast charged wide mark
    have old := sparseMono p h.2.1 (Subset.refl S)
      (div_le_self ((Nat.cast_nonneg _).trans mass) c)
    have bounds : -2 ≤ displacement w t wide ∧ displacement w t wide ≤ 2 := by
      unfold displacement
      cases wide <;> cases w.dir t <;> decide
    exact JointQuote.released ht bounds.1 bounds.2 old (h.2.2.2.2)
      (fun y hy e => Bool.false_ne_true ((h.1 y hy).mp e)) no

theorem jointHistoryTransfer {H : Type} [Fintype H] [DecidableEq H] [DecidableEq X]
    (hu : Width u) (hw : (w.site 0).val < u)
    (S : H → Finset X) (M : H → ℚ) (g : H → Stage)
    (h : ∀ i, History p key w (S i) 11 (M i) (g i))
    (no : ∀ i, ∀ x ∈ S i, (p x).site 44 ≠ Sibling w 43) :
    (∑ v ∈ Fintype.piFinset S, jointAt (w.site 44) (Sibling w 43) (sitesOf p v)) ≤
      (∏ j,M j) * jointMoment (w.site 44) (Sibling w 43)
        (fun j => jointLaw (w.site 44) (Sibling w 43) (alpha (g j)) (jointBeta (g j))) :=
  jointTransfer p S _ _ M _ _ (fun i => jointHistoryQuote hu hw (h i) (no i))

#print axioms jointHistoryTransfer
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
