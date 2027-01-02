import Uniform2754OutsideTripleDestinationDominate
import Uniform2754OutsideTripleDestinationGeometry
import Uniform2754OutsideTripleDestinationPrice
import Alias29ContactsGuardLaw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
open Finset Contacts PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
section
variable {X : Type}

/-- An unnormalised terminal quote for a family of partial trajectories. -/
structure Quote (p : X → Path) (S : Finset X) (x : Site) (M a r δ : ℚ) : Prop where
  mass : (S.card:ℚ) ≤ M
  center : (countSite p S x : ℚ) ≤ M*a
  side : ∀ s ∈ regions x, (countSite p S s : ℚ) ≤ M*(r + shift x δ s)
  valid : a+6*r ≤ 1

variable {p : X → Path} {S : Finset X} {x : Site} {M a r δ : ℚ}

theorem Quote.centered (mass : (S.card:ℚ) ≤ M)
    (loc : ∀ y ∈ S, (p y).site 44=x) : Quote p S x M 1 0 0 := by
  refine ⟨mass,?_,?_,by norm_num⟩
  · simpa [countSite,filter_true_of_mem loc] using mass
  intro s h
  have ne : x≠s := by rintro rfl; exact (regionEnd _).1 h
  have e : countSite p S s=0 := by
    rw [countSite,card_eq_zero,eq_empty_iff_forall_notMem]
    intro y hy
    exact ne ((loc y (mem_filter.mp hy).1).symm.trans (mem_filter.mp hy).2)
  simp [e,shift]

theorem Quote.pad (h : Quote p S x M a r δ) (hm : 0 < M) :
    Cap x (distribution p S M x) a r δ ∧
      ∀ s, (countSite p S s : ℚ) ≤ M * distribution p S M x s := by
  have spare : 0 ≤ 1 - S.card/M := sub_nonneg.mpr (div_le_one_of_le₀ h.mass hm.le)
  have rem (s : Site) : 0 ≤ (if s=x+1 then 1-S.card/M else 0) := ite_nonneg spare le_rfl
  refine ⟨⟨fun s => add_nonneg (div_nonneg (Nat.cast_nonneg _) hm.le) (rem s),?_,?_,?_,h.valid⟩,?_⟩
  · unfold distribution countSite
    rw [sum_add_distrib,←sum_div,←Nat.cast_sum,←card_eq_sum_card_fiberwise
      (f:=fun y => (p y).site 44) (fun _ _ => mem_univ _),sum_ite_eq',if_pos (mem_univ _)]
    ring
  · have e : x ≠ x+1 := by
      intro k
      exact (by decide : (0:Site) ≠ 1) (add_left_cancel ((add_zero _).trans k))
    rw [distribution,if_neg e,add_zero,div_le_iff₀ hm,mul_comm]
    exact h.center
  · intro s m
    have e : s ≠ x+1 := by rintro rfl; exact (regionEnd _).2 m
    rw [distribution,if_neg e,add_zero,div_le_iff₀ hm,mul_comm]
    exact h.side s m
  intro s
  rw [distribution,mul_add,mul_div_cancel₀ _ hm.ne']
  exact le_add_of_nonneg_right (mul_nonneg hm.le (rem s))

/-- Full terminal transfer. The target column is averaged once and every helper
has an independent fresh column after its trajectory has been selected. -/
theorem transfer {H : Type} [Fintype H] [DecidableEq H] [DecidableEq X]
    (p : X → Path) (S : H → Finset X) (x : Site) (M a r δ : H → ℚ)
    (h : ∀ j, Quote p (S j) x (M j) (a j) (r j) (δ j)) :
    (∑ y ∈ Fintype.piFinset S, momentAt x (sitesOf p y) 1) ≤
      (∏ j,M j) * singlePrice x a r := by
  have nn (j) := (Nat.cast_nonneg _).trans (h j).mass
  by_cases pos : ∀ j, 0 < M j
  · let W := fun j => distribution p (S j) (M j) x
    have q := price x W a r δ (fun j => ((h j).pad (pos j)).1)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left q (prod_nonneg fun j _ => nn j))
    rw [countProjection p S (fun e => momentAt x e 1),momentEq,mul_sum]
    apply sum_le_sum
    intro e _
    rw [←mul_assoc,←prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right (prod_le_prod (fun _ _ => Nat.cast_nonneg _)
      (fun j _ => ((h j).pad (pos j)).2 (e j))) (momentPositive ..)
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

#print axioms transfer
end

section
section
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

#print axioms Quote.released
end

section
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

#print axioms aggregate
end

section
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

#print axioms historyTransfer
end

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

#print axioms JointQuote.pad
end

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

#print axioms jointTransfer
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
