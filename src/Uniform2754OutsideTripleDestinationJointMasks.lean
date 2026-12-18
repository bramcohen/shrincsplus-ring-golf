import Uniform2754OutsideTripleDestinationJointRelease
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
open Finset Contacts PhysicalRanks Contacts.Masks
open scoped Classical
noncomputable section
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

#print axioms jointScalar
#print axioms jointHistoryBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
