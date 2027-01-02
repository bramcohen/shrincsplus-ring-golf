import Uniform2754OutsideTripleDestinationTransfer
import Uniform2754OutsideTripleDestinationRelease
import Uniform2754OutsideTripleDestinationRepair
import Alias29ContactsEnvelope
import Alias29ContactsGuardLaw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
noncomputable section
open Finset Contacts PhysicalRanks
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

/-- Count-indexed guard price. J is an upper bound on the number of off
helpers whose last release took place in the ninth ordinary word. -/
def guard (q z J : ℕ) :=
  let j := min (q-z) J
  ∑ t : Column, PhysicalRanks.uniform t * ∑ m : Masks.Mask, Masks.sign m *
    ((PhysicalRanks.price (oneKey t m) 0 (1/2048))^(q-z-j) *
     (PhysicalRanks.price (oneKey t m) 0 (4/2048))^j *
     (PhysicalRanks.price (oneKey t m) 1 0)^z)

variable {H X : Type} [Fintype H] [DecidableEq H]
def live (C : Finset H) (i : H) : ℚ := if i∈C then 1 else 0
def offPrice (C P : Finset H) (i : H) : ℚ :=
  if i∈C then 0 else if i∈P then 4/2048 else 1/2048

theorem group (x : Site) (C P : Finset H) (J : ℕ) (sub : P ⊆ univ \ C)
    (num : P.card = min (Fintype.card H-C.card) J) :
    singlePrice x (live C) (offPrice C P) = guard (Fintype.card H) C.card J := by
  unfold singlePrice guard
  simp only [onePrice]
  refine sum_congr rfl fun t _ => congrArg _ ?_
  refine sum_congr rfl fun m _ => congrArg _ ?_
  let f := fun i => PhysicalRanks.price (oneKey t m) (live C i) (offPrice C P i)
  have l (i) (hi : i ∈ (univ \ C) \ P) : f i =
      PhysicalRanks.price (oneKey t m) 0 (1/2048) := by
    simp only [f,live,offPrice,if_neg (mem_sdiff.mp (mem_sdiff.mp hi).1).2,
      if_neg (mem_sdiff.mp hi).2]
  have u (i) (hi : i ∈ P) : f i = PhysicalRanks.price (oneKey t m) 0 (4/2048) := by
    simp only [f,live,offPrice,if_neg (mem_sdiff.mp (sub hi)).2,if_pos hi]
  have h (i) (hi : i ∈ C) : f i = PhysicalRanks.price (oneKey t m) 1 0 := by
    simp only [f,live,offPrice,if_pos hi]
  change (∏ i,f i) = _
  rw [←prod_sdiff (subset_univ C),←prod_sdiff sub,prod_congr rfl l,prod_congr rfl u,
    prod_congr rfl h,prod_const,prod_const,prod_const,card_sdiff_of_subset sub,
    card_sdiff_of_subset (subset_univ C),card_univ,num]

theorem aggregate [DecidableEq X] (p : X → Path) (S : H → Finset X) (x : Site)
    (M δ : H → ℚ) (C P : Finset H) (J : ℕ) (sub : P ⊆ univ \ C)
    (num : P.card ≤ J)
    (b : ∀ i, Quote p (S i) x (M i) (live C i) (offPrice C P i) (δ i)) :
    (∑ y ∈ Fintype.piFinset S, momentAt x (sitesOf p y) 1) ≤
      (∏ j,M j) * guard (Fintype.card H) C.card J := by
  have h : P.card ≤ Fintype.card H-C.card := by
    simpa only [card_sdiff_of_subset (subset_univ _),card_univ] using card_le_card sub
  obtain ⟨D,inc,off,size⟩ := exists_subsuperset_card_eq sub (le_min h num) (by
    rw [card_sdiff_of_subset (subset_univ C),card_univ];exact min_le_left _ _)
  rw [←group x C D J off size]
  apply transfer p S x M (live C) (offPrice C D) δ
  intro i
  refine ⟨(b i).mass,(b i).center,?_,?_⟩
  · intro s hs
    apply (b i).side s hs |>.trans
    apply mul_le_mul_of_nonneg_left _ ((Nat.cast_nonneg _).trans (b i).mass)
    have e : offPrice C P i ≤ offPrice C D i := by
      by_cases j : i ∈ P
      · simp [offPrice,j,inc j]
      simp only [offPrice,if_neg j]
      split_ifs <;> norm_num
    exact add_le_add_left e _
  unfold live offPrice
  split_ifs <;> norm_num
end
noncomputable section
open Finset Contacts PhysicalRanks
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def middle : Stage → Prop
  | .released a _ _ _ => a=8
  | _ => False

def displacement (w : Path) (t : ℕ) (wide : Bool) : ℤ :=
  (if wide then 2 else 1) * (1-2*(w.dir t).toNat)

def skew (w : Path) : Stage → ℚ
  | .released a i wide _ => tilt (44-(4*a+i+1)) (displacement w (4*a+i) wide)
  | _ => 0

def alpha (g : Stage) : ℚ := if g.live then 1 else 0
def beta (g : Stage) : ℚ := if g.live then 0 else if middle g then 4/2048 else 1/2048

variable {X : Type} {u : ℕ} {p : X → Path} {key : X → Fin u} {w : Path}
  {S : Finset X} {M : ℚ} {g : Stage}

/-- Terminal tariff for the pre-existing ordinary History interface. The
wide release case does not need to spend its additional credit here. -/
theorem historyQuote (hu : Width u) (hw : (w.site 0).val < u)
    (h : History p key w S 11 M g) :
    Quote p S (w.site 44) M (alpha g) (beta g) (skew w g) := by
  have mass := totalHistory hu hw h
  cases g with
  | centered =>
    exact Quote.centered mass (fun y hy => (h.1 y hy).mpr rfl)
  | pending =>
    have bp : beta .pending = 1/2048 := by
      rw [beta,if_neg (by decide),if_neg (show ¬ middle .pending from id)]
    rw [bp]
    change Quote p S (w.site 44) M 0 (1/2048) 0
    refine ⟨mass,?_,?_,by norm_num⟩
    · have empty : countSite p S (w.site 44) = 0 := by
        rw [countSite,card_eq_zero,eq_empty_iff_forall_notMem]
        intro y hy
        exact Bool.false_ne_true ((h.1 y (mem_filter.mp hy).1).mp (mem_filter.mp hy).2)
      simp [empty]
    intro s hs
    have ne : s ≠ w.site 44 := by rintro rfl;exact (regionEnd _).1 hs
    have b := chargedTail hu hw h (filter_subset (fun y => (p y).site 44=s) S)
      s ne (nearby hs) (fun _ hy => (mem_filter.mp hy).2)
    simpa only [countSite,Stage.guardRate,shift,ite_self,add_zero,sub_zero] using b
  | released a i wide mark =>
    have less := h.2.2.1
    have fin := h.2.2.2.1
    let t := 4*a+i
    have ht : t+1 ≤ 44 := by dsimp [t];omega
    have htier : beta (.released a i wide mark) = tariff (44-(t+1)) := by
      have equiv : 8 ≤ 44-(t+1) ∧ 44-(t+1)<12 ↔ a=8 := by dsimp [t];omega
      rw [beta,if_neg (by change ¬ false=true; decide),tariff]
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
    exact Quote.released ht bounds.1 bounds.2 old (h.2.2.2.2)
      (fun y hy e => Bool.false_ne_true ((h.1 y hy).mp e))

variable {H : Type} [Fintype H] [DecidableEq H]
def central (g : H → Stage) := univ.filter fun i => (g i).live
def premium (g : H → Stage) := univ.filter fun i => middle (g i)

theorem historyTransfer [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    (S : H → Finset X) (M : H → ℚ) (g : H → Stage)
    (h : ∀ i, History p key w (S i) 11 (M i) (g i)) (J : ℕ)
    (num : (premium g).card ≤ J) :
    (∑ y ∈ Fintype.piFinset S, momentAt (w.site 44) (sitesOf p y) 1) ≤
      (∏ j,M j) * guard (Fintype.card H) (central g).card J := by
  refine aggregate p S (w.site 44) M (fun i => skew w (g i)) (central g) (premium g) J ?_ num ?_
  · intro i hi
    have e := (mem_filter.mp hi).2
    simp only [central,mem_sdiff,mem_univ,mem_filter,true_and]
    cases b : g i <;> simp [b,middle,Stage.live] at e ⊢
  intro i
  simpa only [live,offPrice,central,premium,mem_filter,mem_univ,true_and,alpha,beta] using
    historyQuote hu hw (h i)
end
noncomputable section
open Finset Contacts PhysicalRanks Contacts.Masks
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

theorem moveBound (F : (H → End) → ℚ) (active : End → Prop)
    (point : ∀ a b, (∀ h, a h=b h ∨ ¬active (a h)) → F a ≤ F b)
    (μ ν : H → I → ℚ) (g : H → I → End)
    (hp : ∀ h i, 0 ≤ μ h i) (hq : ∀ h i, 0 ≤ ν h i)
    (balance : ∀ h, ∑ i,μ h i = ∑ i,ν h i)
    (cap : ∀ h i, active (g h i) → μ h i ≤ ν h i) :
    Masks.average μ g F ≤ Masks.average ν g F := by
  let π (h : H) (z : I × I) := move (μ h) (ν h) z.1 z.2
  have fst (h : H) (i : I) : (∑ j, if Prod.fst j=i then π h j else 0) = μ h i := by
    rw [Fintype.sum_prod_type,sum_comm]
    simpa [π] using moveRow (μ h) (ν h) (balance h) i
  have snd (h : H) (i : I) : (∑ j, if Prod.snd j=i then π h j else 0) = ν h i := by
    rw [Fintype.sum_prod_type]
    simpa [π] using moveCol (μ h) (ν h) (balance h) i
  rw [project μ g π Prod.fst fst,project ν g π Prod.snd snd]
  apply sum_le_sum
  intro y _
  by_cases z : ∏ h,π h (y h) = 0
  · simp [z]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun h _ =>
    movePos (μ h) (ν h) (hp h) (hq h) _ _))
  apply point
  intro h
  have nz : π h (y h) ≠ 0 := fun u => z (prod_eq_zero (mem_univ h) u)
  rcases moveNZ (μ h) (ν h) _ _ nz with eq|lt
  · exact Or.inl (congrArg (g h) eq)
  · exact Or.inr fun k => lt.not_ge (cap h _ k)

def repairBit (a : End) (y : Site) (b c : Bool) :=
  Pair a.x (step y b) ∨ Pair a.mid (step (step y b) c)

def repaired (y : Site) (a : H → End) := ∀ b c, ∃ h, repairBit (a h) y b c

omit [Fintype H] [DecidableEq H] in
theorem repaired_eq (p : Tapes H) (r : H → GuardWord) (y : Site) :
    repaired y (fun h => endAt (helper p h) (r h)) ↔ Joined p 2 44 y := by
  rw [lastMask]
  have e (h) : (endAt (helper p h) (r h)).mid = p.pos h 45 := (p.follows h 44).symm
  simp only [repaired,repairBit,e]
  rfl

theorem bitTouch {a : End} {y : Site} {b c : Bool} (h : repairBit a y b c) :
    Touches a.x y := by
  rcases h with (m|m)|(m|m)
  · exact ⟨false,c,b,c,congrArg (fun z => step z c) m.symm⟩
  · exact ⟨true,c,b,c,congrArg (fun z => step z c) m.symm⟩
  · exact ⟨a.u,false,b,c,m.symm⟩
  · exact ⟨a.u,true,b,c,m.symm⟩

def jointPay (x y : Site) (a : H → End) :=
  ∑ t : Column, PhysicalRanks.uniform t * Masks.ind (Guard a (realize x t) ∧ repaired y a)

omit [Fintype H] [DecidableEq H] in
theorem jointMono (x y : Site) (a b : H → End)
    (e : ∀ h, a h=b h ∨ ¬(Touches (a h).x x ∨ Touches (a h).x y)) :
    jointPay x y a ≤ jointPay x y b := by
  apply sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left _ (by norm_num [PhysicalRanks.uniform])
  have mono : Guard a (realize x t) ∧ repaired y a → Guard b (realize x t) ∧ repaired y b := by
    rw [splitGuard,splitGuard]
    rintro ⟨m,n⟩
    constructor
    · intro i
      obtain ⟨h,u⟩ := m i
      exact ⟨h,by rw [←(e h).resolve_right (fun z => z (Or.inl (affectsTouch (suppliesAffects u))))]; exact u⟩
    intro i j
    obtain ⟨h,u⟩ := n i j
    exact ⟨h,by rw [←(e h).resolve_right (fun z => z (Or.inr (bitTouch u)))]; exact u⟩
  unfold Masks.ind
  split
  · rename_i m;rw [if_pos (mono m)]
  · split <;> norm_num

def jointMoment (x y : Site) (w : H → Site → ℚ) :=
  Masks.average (draws w) decode (jointPay x y)

theorem dominatesJoint (x y : Site) (w v : H → Site → ℚ)
    (hp : ∀ h s, 0 ≤ w h s) (hq : ∀ h s, 0 ≤ v h s)
    (balance : ∀ h, ∑ s,w h s = ∑ s,v h s)
    (cap : ∀ h s, Touches s x ∨ Touches s y → w h s ≤ v h s) :
    jointMoment x y w ≤ jointMoment x y v := by
  apply moveBound _ (fun a => Touches a.x x ∨ Touches a.x y) (jointMono x y)
  · intro h i;exact div_nonneg (hp h i.1) (Nat.cast_nonneg _)
  · intro h i;exact div_nonneg (hq h i.1) (Nat.cast_nonneg _)
  · intro h;unfold draws;rw [drawSum,drawSum,balance]
  · intro h i hit;exact div_le_div_of_nonneg_right (cap h i.1 hit) (Nat.cast_nonneg _)
end
noncomputable section
open Finset Contacts PhysicalRanks
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def stencil (x y : Site) := (regions x ∪ regions y) \ {x,y}

theorem stencilSize (x y : Site) : (stencil x y).card ≤ 12 := by
  refine (card_le_card (sdiff_subset (t:={x,y}))).trans ?_
  simpa only [regionSize] using card_union_le (regions x) (regions y)

theorem activeSite {x y s : Site} (h : Touches s x ∨ Touches s y) :
    s=x ∨ s=y ∨ s ∈ stencil x y := by
  by_cases a : s=x
  · exact Or.inl a
  by_cases b : s=y
  · exact Or.inr (Or.inl b)
  refine Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_union.mpr ?_,by simp [a,b]⟩))
  exact h.imp (fun u => loc a (touchSupport u)) (fun u => loc b (touchSupport u))

theorem quietExists (x y : Site) : ∃ s, ¬(Touches s x ∨ Touches s y) := by
  by_contra! e
  have sub : (univ : Finset Site) ⊆ insert x (insert y (stencil x y)) := by
    intro s _
    simpa only [mem_insert] using activeSite (e s)
  have h := card_le_card sub
  rw [card_univ,show Fintype.card Site = 2049 by simp [Site]] at h
  have := card_insert_le x (insert y (stencil x y))
  have := card_insert_le y (stencil x y)
  have := stencilSize x y
  omega

def quietSite (x y : Site) := Classical.choose (quietExists x y)

def jointLaw (x y : Site) (a r : ℚ) (s : Site) :=
  (if s=x then a else 0) + (if s ∈ stencil x y then r else 0) +
    (if s=quietSite x y then 1-a-(stencil x y).card*r else 0)

theorem jointLawSum (x y : Site) (a r : ℚ) : ∑ s,jointLaw x y a r s = 1 := by
  unfold jointLaw
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  ring

variable {X : Type} {p : X → Path} {S : Finset X} {x y : Site} {M a r : ℚ}

structure JointQuote (p : X → Path) (S : Finset X) (x y : Site) (M a r : ℚ) : Prop where
  mass : (S.card:ℚ) ≤ M
  center : (countSite p S x : ℚ) ≤ M*a
  avoid : ∀ z ∈ S, (p z).site 44 ≠ y
  side : ∀ s ∈ stencil x y, (countSite p S s : ℚ) ≤ M*r
  ha : 0 ≤ a
  hr : 0 ≤ r
  valid : a+12*r ≤ 1

def jointDist (p : X → Path) (S : Finset X) (x y : Site) (M : ℚ) (s : Site) :=
  countSite p S s / M + (if s=quietSite x y then 1-S.card/M else 0)

theorem JointQuote.pad (h : JointQuote p S x y M a r) (hm : 0 < M) :
    (∀ s, 0 ≤ jointDist p S x y M s) ∧
    (∀ s, 0 ≤ jointLaw x y a r s) ∧
    (∑ s,jointDist p S x y M s) = ∑ s,jointLaw x y a r s ∧
    (∀ s, Touches s x ∨ Touches s y → jointDist p S x y M s ≤ jointLaw x y a r s) ∧
    ∀ s, (countSite p S s : ℚ) ≤ M * jointDist p S x y M s := by
  have spare : 0 ≤ 1 - S.card/M := sub_nonneg.mpr (div_le_one_of_le₀ h.mass hm.le)
  have rem (s : Site) : 0 ≤ (if s=quietSite x y then 1-S.card/M else 0) := ite_nonneg spare le_rfl
  have cap : ((stencil x y).card:ℚ)*r ≤ 12*r :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast stencilSize x y) h.hr
  refine ⟨fun s => add_nonneg (div_nonneg (Nat.cast_nonneg _) hm.le) (rem s),?_,?_,?_,?_⟩
  · intro s
    have := h.ha
    have := h.hr
    have := h.valid
    unfold jointLaw; split_ifs <;> linarith
  · rw [jointLawSum]
    unfold jointDist countSite
    rw [sum_add_distrib,←sum_div,←Nat.cast_sum,←card_eq_sum_card_fiberwise
      (f:=fun z => (p z).site 44) (fun _ _ => mem_univ _),sum_ite_eq',if_pos (mem_univ _)]
    ring
  · intro s hs
    have ne : s ≠ quietSite x y := fun k => (Classical.choose_spec (quietExists x y)) (by rw [k] at hs; exact hs)
    rw [jointDist,jointLaw,if_neg ne,if_neg ne,add_zero,add_zero]
    rcases activeSite hs with e|e|e
    · rw [e,if_pos rfl]
      exact le_add_of_le_of_nonneg ((div_le_iff₀ hm).mpr (by rw [mul_comm]; exact h.center))
        (ite_nonneg h.hr le_rfl)
    · have z : countSite p S s = 0 := by
        rw [countSite,card_eq_zero,eq_empty_iff_forall_notMem]
        intro i hi
        exact h.avoid i (mem_filter.mp hi).1 ((mem_filter.mp hi).2.trans e)
      rw [z,Nat.cast_zero,zero_div]
      exact add_nonneg (ite_nonneg h.ha le_rfl) (ite_nonneg h.hr le_rfl)
    · rw [if_pos e]
      exact le_add_of_nonneg_of_le (ite_nonneg h.ha le_rfl)
        ((div_le_iff₀ hm).mpr (by rw [mul_comm];exact h.side s e))
  intro s
  rw [jointDist,mul_add,mul_div_cancel₀ _ hm.ne']
  exact le_add_of_nonneg_right (mul_nonneg hm.le (rem s))
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
