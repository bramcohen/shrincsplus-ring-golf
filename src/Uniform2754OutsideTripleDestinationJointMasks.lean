import Uniform2754OutsideTripleDestinationStencil
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
noncomputable section
open Finset Contacts PhysicalRanks
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X]

def jointAt (x y : Site) (e : H → Site) :=
  avg fun c : H → Column => jointPay x y (fun j => realize (e j) (c j))

theorem jointPositive (x y : Site) (e : H → Site) : 0 ≤ jointAt x y e := by
  unfold jointAt avg
  apply div_nonneg _ (by positivity)
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (by norm_num [PhysicalRanks.uniform]) (by unfold Masks.ind;split <;> norm_num)

theorem jointMomentEq (x y : Site) (w : H → Site → ℚ) :
    jointMoment x y w = ∑ e, (∏ j,w j (e j))*jointAt x y e := by
  rw [jointMoment,Masks.average,←couple.sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  rw [jointAt,avg,Fintype.card_fun,Nat.cast_pow,sum_div,mul_sum]
  apply sum_congr rfl
  intro c _
  change (∏ j, w j (e j) / (Fintype.card Column:ℚ)) *
    jointPay x y (fun j => realize (e j) (c j)) = _
  rw [prod_div_distrib,prod_const,card_univ]
  ring

theorem jointTransfer (p : X → Path) (S : H → Finset X) (x y : Site) (M a r : H → ℚ)
    (h : ∀ j, JointQuote p (S j) x y (M j) (a j) (r j)) :
    (∑ v ∈ Fintype.piFinset S, jointAt x y (sitesOf p v)) ≤
      (∏ j,M j) * jointMoment x y (fun j => jointLaw x y (a j) (r j)) := by
  have nn (j) := (Nat.cast_nonneg _).trans (h j).mass
  by_cases pos : ∀ j, 0 < M j
  · let W := fun j => jointDist p (S j) x y (M j)
    have k (j) := (h j).pad (pos j)
    have q := dominatesJoint x y W (fun j => jointLaw x y (a j) (r j))
      (fun j => (k j).1) (fun j => (k j).2.1) (fun j => (k j).2.2.1)
      (fun j => (k j).2.2.2.1)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left q (prod_nonneg fun j _ => nn j))
    rw [countProjection p S (jointAt x y),jointMomentEq,mul_sum]
    apply sum_le_sum
    intro e _
    rw [←mul_assoc,←prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right (prod_le_prod (fun _ _ => Nat.cast_nonneg _)
      (fun j _ => (k j).2.2.2.2 (e j))) (jointPositive ..)
  push Not at pos
  obtain ⟨j,e⟩ := pos
  have z := le_antisymm e (nn j)
  have emp : S j = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero
    (by exact_mod_cast ((h j).mass.trans e)))
  have no : Fintype.piFinset S = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro y hy
    have k := Fintype.mem_piFinset.mp hy j
    rw [emp] at k
    exact notMem_empty _ k
  rw [no,sum_empty,prod_eq_zero (mem_univ j) z,zero_mul]
end
noncomputable section
open Finset Contacts PhysicalRanks
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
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
end
noncomputable section
open Finset Contacts PhysicalRanks Contacts.Masks
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

abbrev DemandBit := Fin 4 ⊕ Bool × Bool
abbrev JointMask := DemandBit → Bool

def covers (a b : End) (y : Site) : DemandBit → Prop
  | .inl i => supplies a b i
  | .inr (j,k) => repairBit a y j k

def jointSign (m : JointMask) : ℚ := ∏ i, pick (m i) (-1)
def jointSilent (a b : End) (y : Site) (m : JointMask) : ℚ :=
  ∏ i, pick (m i) (ind (¬covers a b y i))

variable {H : Type} [Fintype H]

theorem jointExpand (a : H → End) (b : End) (y : Site) :
    ind (Guard a b ∧ repaired y a) =
      ∑ m : JointMask, jointSign m * ∏ h, jointSilent (a h) b y m := by
  have eq : Guard a b ∧ repaired y a ↔ ∀ i, ∃ h, covers (a h) b y i := by
    rw [splitGuard]
    constructor
    · rintro ⟨u,v⟩ (i|⟨j,k⟩)
      · exact u i
      exact v j k
    intro t
    exact ⟨fun i => t (.inl i),fun j k => t (.inr (j,k))⟩
  rw [eq,allProduct]
  let f := fun (i : DemandBit) (v : Bool) => pick v (-1) *
    ∏ h, pick v (ind (¬covers (a h) b y i))
  have stage (i : DemandBit) : ind (∃ h, covers (a h) b y i) = ∑ v : Bool, f i v := by
    have k : ind (∃ h, covers (a h) b y i) = 1 - ∏ h, ind (¬covers (a h) b y i) := by
      rw [←allProduct]
      by_cases g : ∃ h, covers (a h) b y i
      · have q : ¬∀ h, ¬covers (a h) b y i := not_forall_not.mpr g
        simp [ind,g,q]
      · have q : ∀ h, ¬covers (a h) b y i := not_exists.mp g
        simp [ind,q]
    rw [k]
    simp [f,pick];ring
  simp_rw [stage]
  rw [Fintype.prod_sum f]
  refine sum_congr rfl (fun m _ => ?_)
  unfold f jointSign jointSilent
  rw [prod_mul_distrib,prod_comm (s:=univ) (t:=univ)]

variable [DecidableEq H]
def avoidWeight (w : Site → ℚ) (b : End) (y : Site) (m : JointMask) :=
  ∑ i : Site × Column, perColumn w i * jointSilent (realize i.1 i.2) b y m

def jointAvoids (b : End) (y : Site) (m : JointMask) (a : End) :=
  ∀ i, m i=true → ¬covers a b y i

theorem jointSilentEq (a b : End) (y : Site) (m : JointMask) :
    jointSilent a b y m = ind (jointAvoids b y m a) := by
  unfold jointSilent jointAvoids
  rw [allProduct]
  apply prod_congr rfl
  intro i _
  cases d : m i <;> simp [pick,ind]

theorem jointScalar (x y : Site) (a r : ℚ) (t : Column) (m : JointMask) :
    avoidWeight (jointLaw x y a r) (realize x t) y m =
      1 - (a*(hitsAt realize (jointAvoids (realize x t) y m) x : ℚ)
        + r*∑ s ∈ stencil x y, (hitsAt realize (jointAvoids (realize x t) y m) s : ℚ))/1020 := by
  have q (i : Column) : jointAvoids (realize x t) y m (realize (quietSite x y) i) := by
    intro j _ h
    have e : ¬(Touches (quietSite x y) x ∨ Touches (quietSite x y) y) :=
      Classical.choose_spec (quietExists x y)
    rcases j with j|⟨u,v⟩
    · exact e (Or.inl (affectsTouch (suppliesAffects h)))
    exact e (Or.inr (bitTouch h))
  have z : hitsAt realize (jointAvoids (realize x t) y m) (quietSite x y) = 0 := by
    simp [hitsAt,q]
  unfold avoidWeight
  simp_rw [jointSilentEq]
  rw [Fintype.sum_prod_type]
  simp_rw [singleSite]
  rw [sum_sub_distrib,jointLawSum,←sum_div,cardColumn]
  unfold jointLaw
  simp only [add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,if_true,
    z,Nat.cast_zero,mul_zero,add_zero]
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,mul_sum]
  norm_num

theorem jointMean (x y : Site) (w : H → Site → ℚ) :
    jointMoment x y w = ∑ t : Column, PhysicalRanks.uniform t *
      ∑ m : JointMask, jointSign m * ∏ h, avoidWeight (w h) (realize x t) y m := by
  unfold jointMoment jointPay
  rw [avgSum]
  refine sum_congr rfl fun t _ => ?_
  rw [avgScale]
  apply congrArg
  simp_rw [jointExpand]
  rw [avgSum]
  refine sum_congr rfl fun m _ => ?_
  rw [avgScale,avgProduct _ _ (fun a => jointSilent a (realize x t) y m)]
  rfl

def jointGuard (x y : Site) (q z J : ℕ) :=
  let j := min (q-z) J
  ∑ t : Column, PhysicalRanks.uniform t * ∑ m : JointMask, jointSign m *
    ((avoidWeight (jointLaw x y 0 (1/2048)) (realize x t) y m)^(q-z-j) *
     (avoidWeight (jointLaw x y 0 (8/2048)) (realize x t) y m)^j *
     (avoidWeight (jointLaw x y 1 0) (realize x t) y m)^z)

def jointOffPrice (C P : Finset H) (i : H) : ℚ :=
  if i∈C then 0 else if i∈P then 8/2048 else 1/2048

theorem jointGroup (x y : Site) (C P : Finset H) (J : ℕ) (sub : P ⊆ univ \ C)
    (num : P.card = min (Fintype.card H-C.card) J) :
    jointMoment x y (fun i => jointLaw x y (live C i) (jointOffPrice C P i)) =
      jointGuard x y (Fintype.card H) C.card J := by
  rw [jointMean]
  unfold jointGuard
  refine sum_congr rfl fun t _ => congrArg _ ?_
  refine sum_congr rfl fun m _ => congrArg _ ?_
  let f := fun i => avoidWeight (jointLaw x y (live C i) (jointOffPrice C P i)) (realize x t) y m
  have l (i) (hi : i ∈ (univ \ C) \ P) : f i =
      avoidWeight (jointLaw x y 0 (1/2048)) (realize x t) y m := by
    simp only [f,live,jointOffPrice,if_neg (mem_sdiff.mp (mem_sdiff.mp hi).1).2,
      if_neg (mem_sdiff.mp hi).2]
  have u (i) (hi : i ∈ P) : f i = avoidWeight (jointLaw x y 0 (8/2048)) (realize x t) y m := by
    simp only [f,live,jointOffPrice,if_neg (mem_sdiff.mp (sub hi)).2,if_pos hi]
  have h (i) (hi : i ∈ C) : f i = avoidWeight (jointLaw x y 1 0) (realize x t) y m := by
    simp only [f,live,jointOffPrice,if_pos hi]
  change (∏ i,f i) = _
  rw [←prod_sdiff (subset_univ C),←prod_sdiff sub,prod_congr rfl l,prod_congr rfl u,
    prod_congr rfl h,prod_const,prod_const,prod_const,card_sdiff_of_subset sub,
    card_sdiff_of_subset (subset_univ C),card_univ,num]

theorem jointAggregate {X : Type} [DecidableEq X] (p : X → Path) (S : H → Finset X) (x y : Site)
    (M : H → ℚ) (C P : Finset H) (J : ℕ) (sub : P ⊆ univ \ C)
    (num : P.card ≤ J)
    (b : ∀ i, JointQuote p (S i) x y (M i) (live C i) (jointOffPrice C P i)) :
    (∑ v ∈ Fintype.piFinset S, jointAt x y (sitesOf p v)) ≤
      (∏ j,M j) * jointGuard x y (Fintype.card H) C.card J := by
  have h : P.card ≤ Fintype.card H-C.card := by
    simpa only [card_sdiff_of_subset (subset_univ _),card_univ] using card_le_card sub
  obtain ⟨D,inc,off,size⟩ := exists_subsuperset_card_eq sub (le_min h num) (by
    rw [card_sdiff_of_subset (subset_univ C),card_univ];exact min_le_left _ _)
  rw [←jointGroup x y C D J off size]
  apply jointTransfer p S x y M (live C) (jointOffPrice C D)
  intro i
  refine ⟨(b i).mass,(b i).center,(b i).avoid,?_,(b i).ha,?_,?_⟩
  · intro s hs
    apply (b i).side s hs |>.trans
    apply mul_le_mul_of_nonneg_left _ ((Nat.cast_nonneg _).trans (b i).mass)
    have e : jointOffPrice C P i ≤ jointOffPrice C D i := by
      by_cases j : i ∈ P
      · simp [jointOffPrice,j,inc j]
      simp only [jointOffPrice,if_neg j]
      split_ifs <;> norm_num
    exact e
  · unfold jointOffPrice;split_ifs <;> norm_num
  unfold live jointOffPrice
  split_ifs <;> norm_num

theorem jointHistoryBound {X : Type} {u : ℕ} {p : X → Path} {key : X → Fin u} {w : Path}
    [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    (S : H → Finset X) (M : H → ℚ) (g : H → Stage)
    (h : ∀ i, History p key w (S i) 11 (M i) (g i))
    (no : ∀ i, ∀ v ∈ S i, (p v).site 44 ≠ Sibling w 43) (J : ℕ)
    (num : (premium g).card ≤ J) :
    (∑ y ∈ Fintype.piFinset S, jointAt (w.site 44) (Sibling w 43) (sitesOf p y)) ≤
      (∏ j,M j) * jointGuard (w.site 44) (Sibling w 43) (Fintype.card H) (central g).card J := by
  refine jointAggregate p S (w.site 44) (Sibling w 43) M (central g) (premium g) J ?_ num ?_
  · intro i hi
    have e := (mem_filter.mp hi).2
    simp only [central,mem_sdiff,mem_univ,mem_filter,true_and]
    cases b : g i <;> simp [b,middle,Stage.live] at e ⊢
  intro i
  simpa only [live,jointOffPrice,central,premium,mem_filter,mem_univ,true_and,alpha,jointBeta] using
    jointHistoryQuote hu hw (h i) (no i)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
