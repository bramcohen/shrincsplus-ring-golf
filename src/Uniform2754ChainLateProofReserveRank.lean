import Uniform2754ChainLateProofReserve
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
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
#print axioms Reserve.clamp
#print axioms Reserve.unpaid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
