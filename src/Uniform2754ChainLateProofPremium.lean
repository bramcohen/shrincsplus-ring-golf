import Uniform2754ChainLateProofReserve
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

variable {v : Population k n j x} (r : Reserve v)
theorem Reserve.ranked {p : Profile}
    (high : (univ.filter (fun a => 4 < r.net a)).card ≤ p.high)
    (mid : (univ.filter (fun a => 2 < r.net a)).card ≤ p.high + p.mid)
    (recent : (univ.filter (fun a => 1 < r.net a)).card ≤ p.recent) :
    r.fits p := by
  refine ⟨(Tuple.sort fun i => -r.net i).symm,fun a => ?_⟩
  unfold Profile.rate
  split
  · refine (r.netLE a).trans ?_
    unfold Population.base datedRate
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
    · exact le_of_not_gt fun gt => h ((Profile.rank r.net a 4 gt).trans_le high)
    next m =>
      split
      · exact le_of_not_gt fun gt => m ((Profile.rank r.net a 2 gt).trans_le mid)
      next g => exact le_of_not_gt fun gt => g ((Profile.rank r.net a 1 gt).trans_le recent)

theorem Reserve.clamp {a b c : ℕ}
    (z : (univ.filter (fun i => 1 < r.net i)).card ≤ a)
    (h : (univ.filter (fun i => 4 < r.net i)).card ≤ b)
    (m : (univ.filter (fun i => 2 < r.net i)).card ≤ b+c) :
    r.fits (packed n a b c) := by
  let S := fun t : ℚ => univ.filter (fun i => t < r.net i)
  have mono (s t : ℚ) (e : s ≤ t) : (S t).card ≤ (S s).card := by
    apply card_le_card
    exact fun i hi => mem_filter.mpr ⟨mem_univ _,e.trans_lt (mem_filter.mp hi).2⟩
  have u : (S 1).card ≤ n := by simpa using card_le_univ (S 1)
  have v₂ := mono 1 2 (by norm_num)
  have v₄ := mono 2 4 (by norm_num)
  change (S 1).card ≤ a at z
  change (S 4).card ≤ b at h
  change (S 2).card ≤ b+c at m
  apply r.ranked
  · change (S 4).card ≤ min (min n a) b
    omega
  · change (S 2).card ≤ min (min n a) b + min (min n a - min (min n a) b) c
    omega
  · exact le_min u z



def Reserve.outstanding (s : Finset (Fin n)) := s.filter fun i => r.fee i < priorFee (v.d i)

theorem Reserve.unpaid {i : Fin n} {t : ℚ} (ht : 2 ≤ t) (e : t < r.net i) :
    r.fee i < priorFee (v.d i) := by
  have h := v.expensive i t ht (e.trans_le (r.netLE i))
  have sub : v.base i ≤ 2 * (priorFee (v.d i) : ℚ) := by
    have u := disjoint_right.mp v.disjoint h.1
    have c : i ∉ v.C := fun hi => disjoint_left.mp v.separate hi (mem_union_left _ h.1)
    simp only [Population.base,datedRate,if_neg c,if_neg u]
    norm_cast
    refine (min_le_left _ _).trans (Nat.mul_le_mul_right _ ?_)
    unfold baseFee
    simp only
    split <;> decide
  have a := (lt_div_iff₀ (zero_lt_one.trans_le (r.one i))).mp (ht.trans_lt e)
  linarith
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

variable {v : Population k n j x} (r : Reserve v)

def Reserve.tag (l u : ℕ) := r.outstanding (oddGap v l u)

theorem Reserve.whereExpensive (b c : ℕ) (date : j = b+c)
    (t : ℚ) (ht : t = 2 ∨ t = 4) :
    univ.filter (fun i => t < r.net i) ⊆
      r.tag b (j+1) ∪ r.tag (b-4) b ∪ r.tag (b-8) (b-4) ∪
        (if c = 0 ∧ t = 2 then r.tag (b-12) (b-8) else ∅) := by
  intro i hi
  have gt := (mem_filter.mp hi).2
  have two : 2 ≤ t := by rcases ht with h|h <;> rw [h] <;> norm_num
  have unpaid := r.unpaid two gt
  obtain ⟨hr,hd,lt,lt'⟩ := v.expensive i t two (gt.trans_le (r.netLE i))
  obtain ⟨lo,up,_⟩ := v.valid i hr
  rcases ht with rfl | rfl
  · have g := tagWindow v b c date 10 (.inr rfl) (mem_filter.mpr ⟨hr,hd,lt⟩)
    by_cases e : c=0 <;> simpa [tag,outstanding,unpaid,e] using g
  · have g := tagWindow v b c date 9 (.inl rfl) (mem_filter.mpr ⟨hr,hd,lt' le_rfl⟩)
    norm_num [tag,outstanding,unpaid] at g ⊢
    exact g

theorem Reserve.windows (b c : ℕ) (date : j = b+c) (hc : c < 4)
    (w X Y Z tx ty tz : ℕ)
    (hw : (v.C ∪ window v b (j+1)).card ≤ w)
    (hx : (window v (b-4) b).card ≤ X)
    (hy : (window v (b-8) (b-4)).card ≤ Y)
    (hz : (window v (b-12) (b-8)).card ≤ Z)
    (cur : (r.tag b (j+1)).card ≤ 1)
    (px : (r.tag (b-4) b).card ≤ tx)
    (py : (r.tag (b-8) (b-4)).card ≤ ty)
    (pz : (r.tag (b-12) (b-8)).card ≤ tz) :
    r.fits (packed n (w+X+Y+if c<2 then Z else 0)
      ((if w>0 then 1 else 0)+tx+ty) (if c=0 then tz else 0)) := by
  have now : (r.tag b (j+1)).card ≤ (if w>0 then 1 else 0) := by
    split
    · exact cur
    · have sub : r.tag b (j+1) ⊆ v.C ∪ window v b (j+1) :=
        (filter_subset _ _).trans ((filter_subset _ _).trans subset_union_right)
      have := card_le_card sub
      omega
  apply r.clamp
  · refine le_trans (card_le_card ?_) (threePlus (dateWindow v b c date hc) hw hx hy ?_)
    · intro i hi
      have e := v.recent i ((mem_filter.mp hi).2.trans_le (r.netLE i))
      simpa only [active,mem_union,mem_filter] using e
    · by_cases e : c < 2 <;> simp [e,hz]
  · simpa using threePlus (r.whereExpensive b c date 4 (.inr rfl)) now px py
      (z:=0) (by simp)
  · refine threePlus (r.whereExpensive b c date 2 (.inl rfl)) now px py ?_
    by_cases e : c=0 <;> simp [e,pz]
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

variable (v : Population k n j x)

def feeAt (i : Fin n) : ℚ := if i ∈ v.R then priorFee (v.d i) else 1
theorem feeAt_one (i : Fin n) : 1 ≤ feeAt v i := by
  unfold feeAt priorFee
  split_ifs <;> norm_num

def leave (keep : Finset (Fin n)) : Reserve v where
  fee i := if i ∈ keep then 1 else feeAt v i
  one i := by split <;> [exact le_rfl;exact feeAt_one v i]

theorem leave_cost (keep : Finset (Fin n)) :
    (leave v keep).cost = (∏ i, feeAt v i) / ∏ i ∈ keep, feeAt v i := by
  have pos : 0 < ∏ i ∈ keep, feeAt v i :=
    prod_pos fun i _ => zero_lt_one.trans_le (feeAt_one v i)
  apply (eq_div_iff pos.ne').mpr
  have h : ∏ i ∈ keep, feeAt v i = ∏ i, if i ∈ keep then feeAt v i else 1 := by
    rw [←prod_filter]
    simp
  rw [h,Reserve.cost,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [leave]
  split <;> simp

theorem leave_tag (keep : Finset (Fin n)) (l u : ℕ) :
    (leave v keep).tag l u = keep ∩ oddGap v l u := by
  ext i
  unfold Reserve.tag Reserve.outstanding
  rw [mem_filter,mem_inter]
  by_cases hm : i ∈ oddGap v l u
  · obtain ⟨w,e⟩ := mem_filter.mp hm
    have hr := (mem_filter.mp w).1
    have g : 1 < (priorFee (v.d i):ℚ) := by
      unfold priorFee
      split_ifs <;> first | contradiction | norm_num
    by_cases hi : i ∈ keep <;> simp [leave,feeAt,hi,hm,hr,g]
  · simp [hm]

def blockId (i : Fin n) := (v.r i - 1) / 4

theorem leave_single (keep : Finset (Fin n)) (unique : Set.InjOn (blockId v) (↑keep))
    (l u : ℕ) (start : l % 4 = 0) (span : u ≤ l + 4) :
    ((leave v keep).tag l u).card ≤ 1 := by
  rw [leave_tag,card_le_one]
  intro i hi a ha
  simp only [mem_inter,oddGap,window,mem_filter] at hi ha
  apply unique hi.1 ha.1
  unfold blockId
  omega
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
