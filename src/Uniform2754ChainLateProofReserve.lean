import Uniform2754ChainLateProofProfileBound
import Mathlib.Data.Fin.Tuple.Sort
import Uniform2754ChainLateProofPopulation
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

theorem Profile.rank (r : Fin n → ℚ) (a : Fin n) (t : ℚ) (ht : t < r a) :
    ((Tuple.sort fun i => -r i).symm a).val < (univ.filter (fun i => t < r i)).card := by
  let e := Tuple.sort fun i => -r i
  have sub : (Iic (e.symm a)).image e ⊆ univ.filter (fun i => t < r i) := by
    intro b hb
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
    have le : -r (e c) ≤ -r (e (e.symm a)) :=
      Tuple.monotone_sort (fun i => -r i) (mem_Iic.mp hc)
    rw [Equiv.apply_symm_apply] at le
    exact mem_filter.mpr ⟨mem_univ _,ht.trans_le (neg_le_neg_iff.mp le)⟩
  have m := card_le_card sub
  rw [card_image_of_injective _ e.injective,Fin.card_Iic] at m
  exact m

theorem Profile.ofCounts {p : Profile} {v : Population k n j x}
    (high : (univ.filter (fun a => 4 < v.base a)).card ≤ p.high)
    (mid : (univ.filter (fun a => 2 < v.base a)).card ≤ p.high + p.mid)
    (recent : (univ.filter (fun a => 1 < v.base a)).card ≤ p.recent) :
    p.covers v := by
  refine ⟨(Tuple.sort fun i => -v.base i).symm,fun a => ?_⟩
  unfold Profile.rate
  split
  · unfold Population.base datedRate
    split_ifs
    · norm_num
    · norm_num
    · norm_cast
      apply le_trans (min_le_left _ _)
      unfold baseFee priorFee
      simp only
      split_ifs <;> norm_num
  next h =>
    split
    · exact le_of_not_gt fun gt => h ((rank v.base a 4 gt).trans_le high)
    next m =>
      split
      · exact le_of_not_gt fun gt => m ((rank v.base a 2 gt).trans_le mid)
      next r => exact le_of_not_gt fun gt => r ((rank v.base a 1 gt).trans_le recent)
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


theorem datedLimits (t r : ℕ) (d : ℤ) :
    (11 ≤ t-r → dated t r d ≤ 1) ∧ (10 ≤ t-r → dated t r d ≤ 2) ∧
    (9 ≤ t-r → dated t r d ≤ 4) ∧ (d.natAbs=1 → dated t r d ≤ 2) := by
  unfold dated
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · apply le_trans (min_le_right _ _)
    rw [show 11-(t-r) = 0 by omega,pow_zero]
  · apply le_trans (min_le_right _ _)
    exact Nat.pow_le_pow_right (n:=2) (j:=1) (by decide) (by omega)
  · apply le_trans (min_le_right _ _)
    exact Nat.pow_le_pow_right (n:=2) (j:=2) (by decide) (by omega)
  · apply le_trans (min_le_left _ _)
    simp [priorFee,h,baseFee]
    split <;> decide

theorem Population.expensive (v : Population k n j x) (a : Fin n) (t : ℚ)
    (ht : 2 ≤ t) (e : t < v.base a) :
    a ∈ v.R ∧ (v.d a).natAbs ≠ 1 ∧ j+1-v.r a < 10 ∧ (4 ≤ t → j+1-v.r a < 9) := by
  have z := v.all a
  simp only [mem_union] at z
  unfold Population.base datedRate at e
  split at e
  · linarith
  next hc =>
    split at e
    · linarith
    next hu =>
      have b : 2 < dated (j+1) (v.r a) (v.d a) := by exact_mod_cast ht.trans_lt e
      obtain ⟨_,l,m,u⟩ := datedLimits (j+1) (v.r a) (v.d a)
      refine ⟨by tauto, fun eq => (u eq).not_gt b,lt_of_not_ge fun h => (l h).not_gt b,?_⟩
      intro g
      have f : 4 < dated (j+1) (v.r a) (v.d a) := by exact_mod_cast g.trans_lt e
      exact lt_of_not_ge fun h => (m h).not_gt f

theorem Population.recent (v : Population k n j x) (a : Fin n) (e : 1 < v.base a) :
    a ∈ v.C ∨ (a ∈ v.R ∧ j+1-v.r a < 11) := by
  have z := v.all a
  simp only [mem_union] at z
  unfold Population.base datedRate at e
  split at e
  · exact .inl (by assumption)
  next hc =>
    split at e
    · exact (lt_irrefl _ e).elim
    next hu =>
      have b : 1 < dated (j+1) (v.r a) (v.d a) := by exact_mod_cast e
      exact .inr ⟨by tauto,lt_of_not_ge fun h => ((datedLimits _ _ _).1 h).not_gt b⟩
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

def packed (n recent high mid : ℕ) : Profile :=
  let r := min n recent
  let h := min r high
  ⟨r,h,min (r-h) mid⟩

theorem packedCovers {v : Population k n j x} {a b c : ℕ}
    (r : (univ.filter (fun i => 1 < v.base i)).card ≤ a)
    (h : (univ.filter (fun i => 4 < v.base i)).card ≤ b)
    (m : (univ.filter (fun i => 2 < v.base i)).card ≤ b+c) :
    (packed n a b c).covers v := by
  let S := fun t : ℚ => univ.filter (fun i => t < v.base i)
  have mono (s t : ℚ) (e : s ≤ t) : (S t).card ≤ (S s).card := by
    apply card_le_card
    exact fun i hi => mem_filter.mpr ⟨mem_univ _,e.trans_lt (mem_filter.mp hi).2⟩
  have u : (S 1).card ≤ n := by simpa using card_le_univ (S 1)
  have v₂ := mono 1 2 (by norm_num)
  have v₄ := mono 2 4 (by norm_num)
  change (S 1).card ≤ a at r
  change (S 4).card ≤ b at h
  change (S 2).card ≤ b+c at m
  apply Profile.ofCounts
  · change (S 4).card ≤ min (min n a) b
    omega
  · change (S 2).card ≤ min (min n a) b + min (min n a - min (min n a) b) c
    omega
  · exact le_min u r

def flagged (v : Population k n j x) (age : ℕ) :=
  v.R.filter fun i => (v.d i).natAbs ≠ 1 ∧ j+1 - v.r i < age

def active (v : Population k n j x) :=
  v.C ∪ v.R.filter (fun i => j+1 - v.r i < 11)

theorem packedFromDates {v : Population k n j x} {a b c : ℕ}
    (r : (active v).card ≤ a) (h : (flagged v 9).card ≤ b)
    (m : (flagged v 10).card ≤ b+c) :
    (packed n a b c).covers v := by
  apply packedCovers
  · refine le_trans (card_le_card ?_) r
    intro i hi
    simpa only [active,mem_union,mem_filter] using v.recent i (mem_filter.mp hi).2
  · refine le_trans (card_le_card ?_) h
    intro i hi
    obtain ⟨a₁,a₂,_,a₄⟩ := v.expensive i 4 (by norm_num) (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨a₁,a₂,a₄ le_rfl⟩
  · refine le_trans (card_le_card ?_) m
    intro i hi
    obtain ⟨a₁,a₂,a₃,_⟩ := v.expensive i 2 le_rfl (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨a₁,a₂,a₃⟩
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


def window (v : Population k n j x) (start stop : ℕ) :=
  v.R.filter fun i => start < v.r i ∧ v.r i ≤ stop

def oddGap (v : Population k n j x) (start stop : ℕ) :=
  (window v start stop).filter fun i => (v.d i).natAbs ≠ 1

theorem dateWindow (v : Population k n j x) (b c : ℕ) (date : j = b+c) (hc : c<4) :
    active v ⊆ (v.C ∪ window v b (j+1)) ∪ window v (b-4) b ∪ window v (b-8) (b-4) ∪
      (if c < 2 then window v (b-12) (b-8) else ∅) := by
  intro i hi
  rcases mem_union.mp hi with hi | hi
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ hi)))
  obtain ⟨hr,age⟩ := mem_filter.mp hi
  obtain ⟨lo,up,_⟩ := v.valid i hr
  split <;> simp only [mem_union,window,mem_filter,hr,true_and,notMem_empty,or_false] <;> omega

theorem tagWindow (v : Population k n j x) (b c : ℕ) (date : j = b+c) (age : ℕ)
    (ha : age = 9 ∨ age = 10) :
    flagged v age ⊆ oddGap v b (j+1) ∪ oddGap v (b-4) b ∪ oddGap v (b-8) (b-4) ∪
      (if c = 0 ∧ age = 10 then oddGap v (b-12) (b-8) else ∅) := by
  intro i hi
  obtain ⟨hr,ne,lt⟩ := mem_filter.mp hi
  obtain ⟨lo,up,_⟩ := v.valid i hr
  split <;> simp only [mem_union,oddGap,window,mem_filter,hr,ne,true_and,and_true,notMem_empty,or_false] <;> omega

theorem threePlus {s a b c d : Finset (Fin n)} {w x y z : ℕ}
    (sub : s ⊆ a ∪ b ∪ c ∪ d) (hw : a.card ≤ w) (hx : b.card ≤ x)
    (hy : c.card ≤ y) (hz : d.card ≤ z) : s.card ≤ w+x+y+z := by
  have h := card_le_card sub
  have := card_union_le (a ∪ b ∪ c) d
  have e := card_union_le (a ∪ b) c
  have f := card_union_le a b
  omega

theorem fromWindows (v : Population k n j x) (b c : ℕ) (date : j = b+c) (hc : c < 4)
    (w X Y Z tx ty tz : ℕ)
    (hw : (v.C ∪ window v b (j+1)).card ≤ w)
    (hx : (window v (b-4) b).card ≤ X)
    (hy : (window v (b-8) (b-4)).card ≤ Y)
    (hz : (window v (b-12) (b-8)).card ≤ Z)
    (cur : (oddGap v b (j+1)).card ≤ 1)
    (px : (oddGap v (b-4) b).card ≤ tx)
    (py : (oddGap v (b-8) (b-4)).card ≤ ty)
    (pz : (oddGap v (b-12) (b-8)).card ≤ tz) :
    (packed n (w+X+Y+if c<2 then Z else 0)
      ((if w>0 then 1 else 0)+tx+ty) (if c=0 then tz else 0)).covers v := by
  have now : (oddGap v b (j+1)).card ≤ (if w>0 then 1 else 0) := by
    split
    · exact cur
    · have sub : oddGap v b (j+1) ⊆ v.C ∪ window v b (j+1) :=
        (filter_subset _ _).trans subset_union_right
      have := card_le_card sub
      omega
  apply packedFromDates
  · refine threePlus (dateWindow v b c date hc) hw hx hy ?_
    split <;> simp_all only [card_empty,le_refl]
  · simpa using threePlus (tagWindow v b c date 9 (.inl rfl)) now px py
      (z:=0) (by simp)
  · refine threePlus (tagWindow v b c date 10 (.inr rfl)) now px py ?_
    by_cases e : c=0 <;> simp [e,pz]
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

structure Reserve (v : Population k n j x) where
  fee : Fin n → ℚ
  one : ∀ i, 1 ≤ fee i

variable {v : Population k n j x} (r : Reserve v)

def Reserve.net (i : Fin n) := v.base i / r.fee i
def Reserve.cost := ∏ i, r.fee i

theorem Reserve.netLE (i : Fin n) : r.net i ≤ v.base i := by
  have nn : 0 ≤ v.base i := by unfold Population.base datedRate; split_ifs <;> positivity
  exact div_le_self nn (r.one i)

def Reserve.fits (p : Profile) := ∃ e : Equiv.Perm (Fin n), ∀ a, r.net a ≤ p.rate (e a).val

theorem Reserve.price {p : Profile} (fits : r.fits p) (d : ℕ) :
    v.price d ≤ probability (history v.H) * r.cost * 2 * p.quote k n j d := by
  obtain ⟨e,h⟩ := fits
  have nn : 0 ≤ degreeScale k.val (j+1) := le_trans zero_le_one (le_max_left ..)
  have fnn (i : Fin n) : 0 ≤ r.fee i := zero_le_one.trans (r.one i)
  let u := fun a => p.rate (e a).val / 2048 * degreeScale k.val (j+1)
  have un (i : Fin n) : 0 ≤ u i := by
    unfold u Profile.rate
    split_ifs <;> positivity
  have le (i : Fin n) : v.unit i ≤ r.fee i * u i := by
    have g := (div_le_iff₀ (zero_lt_one.trans_le (r.one i))).mp (h i)
    unfold Population.unit u
    refine (mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ degreeScale k.val (j+1)/2048)).trans_eq ?_
    ring
  have comp : orderedCost univ v.unit d ≤ r.cost * orderedCost univ u d := by
    unfold orderedCost subsetCost
    rw [mul_left_comm r.cost ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    refine (prod_le_prod (fun a _ => v.rateNN a) (fun a _ => le a)).trans ?_
    rw [prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right
      (prod_le_prod_of_subset_of_one_le (subset_univ _) (fun a _ => fnn a) (fun a _ _ => r.one a))
      (prod_nonneg fun a _ => un a)
  have val : orderedCost univ u d = p.quote k n j d := by
    unfold u Profile.quote
    rw [scaleProd,p.permuted]
  rw [val] at comp
  unfold Population.price
  refine (mul_le_mul_of_nonneg_left comp (mul_nonneg (probNN _) (by norm_num))).trans_eq ?_
  ring
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
