import Uniform2754ChainLateProofReserveWindows
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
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

#print axioms leave_cost
#print axioms leave_single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
