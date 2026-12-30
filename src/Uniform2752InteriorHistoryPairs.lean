import Uniform2752InteriorHistoryBridge
import Uniform2752InteriorFoldSpill

/-! BandPort2752 §2 at the split-share handoff. The numerical
hypothesis concerns the sum over cases, before rounding. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch

variable (F : ∀ k q, Family k q) {f : Kernel} {cs : Fin 3 → ℕ → ℕ}

def ScaledSound (f : Kernel) : Prop :=
  ∀ k q, 4 ≤ q → q ≤ 28 → ∀ c ∈ cases selected k q,
    avg (fun a => avg ((F k q).toPaths.sched selected c a)) ≤ handoff * kernelCost f k q c

def pairY (f : Kernel) (k : Fin 3) (q : ℕ) : ℕ :=
  ∑ c ∈ cases selected k q, f k q c (previous k q c)

def PairBound (f : Kernel) (cs : Fin 3 → ℕ → ℕ) : Prop :=
  ∀ k q, 4 ≤ q → q ≤ 28 →
    W k q * ((pairY f k q : ℚ) / ((16 * 2^k.val : ℚ)^q * 2^200)) ≤ cs k q

theorem pair_bound (pays : ∀ k q, (F k q).Pays)
    (event : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ a r,
      interiorD k (i.val+1) a r → Helpers.A k (i.val+1) a r → (F k (i.val+1)).E a r)
    (hf : ScaledSound F f) (wt : PairBound f cs)
    (k : Fin 3) (i : Fin 28) (lo : 4 ≤ i.val + 1) :
    W k (i.val+1) * prob (i.val+1) (fun a r =>
      interiorD k (i.val+1) a r ∧ Helpers.A k (i.val+1) a r) ≤ handoff * cs k (i.val+1) := by
  let q := i.val+1
  have hi : q ≤ 28 := i.isLt
  let s := (F k q).toPaths.sched selected
  have h : prob q (fun a r => interiorD k q a r ∧ Helpers.A k q a r) ≤
      ∑ c ∈ cases selected k q, avg (fun a => avg (s c a)) := by
    unfold prob
    rw [← avg_fsum]
    refine avgMono fun a => ?_
    rw [← avg_fsum]
    refine avgMono fun r => ?_
    unfold Masks.ind
    split_ifs with hE
    · exact (F k q).toPaths.dom selected (Nat.succ_pos _) a r
        (covers F pays event k i lo a r hE.1 hE.2)
    · exact sum_nonneg fun c _ => (F k q).toPaths.nonneg selected c a r
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (wt k q lo hi)
    (show 0 ≤ handoff by norm_num [handoff]))
  rw [mul_left_comm handoff]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) (W_nonneg k q)
  rw [pairY,Nat.cast_sum,Finset.sum_div,Finset.mul_sum]
  exact sum_le_sum (hf k q lo hi)

def tickSum (cs : Fin 3 → ℕ → ℕ) : ℕ :=
  ∑ k : Fin 3, ∑ i : Fin 28, if 4 ≤ i.val+1 then cs k (i.val+1) else 0

theorem tick_total (total : tickSum cs ≤ 2220768243) :
    (∑ k : Fin 3, ∑ i : Fin 28, if 4 ≤ i.val+1 then
      (spillTicks k (i.val+1) : ℚ) + handoff * cs k (i.val+1) else 0) ≤ 2233210306 := by
  have eq : (∑ k : Fin 3, ∑ i : Fin 28, if 4 ≤ i.val+1 then
      (spillTicks k (i.val+1) : ℚ) + handoff * cs k (i.val+1) else 0) =
      (tickSum spillTicks : ℚ) + handoff * tickSum cs := by
    simp only [tickSum,Nat.cast_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
    split <;> simp
  have sp : tickSum spillTicks = 3752528 := spill_ceil_sum
  have cap : (tickSum cs : ℚ) ≤ 2220768243 := by exact_mod_cast total
  rw [eq,sp,handoff]
  linarith only [cap]

theorem joint_bound (pays : ∀ k q, (F k q).Pays)
    (event : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ a r,
      interiorD k (i.val+1) a r → Helpers.A k (i.val+1) a r → (F k (i.val+1)).E a r)
    (hf : ScaledSound F f) (wt : PairBound f cs) (total : tickSum cs ≤ 2220768243) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2 := by
  have bound := joint_of_rows Helpers.A Helpers.B₁ Helpers.B₂ Helpers.B₃ Helpers.B₄
    Helpers.h₁ Helpers.h₂ Helpers.h₃ Helpers.h₄ Helpers.cover
    (fun k q => (spillTicks k q : ℚ)) (fun k q => handoff * cs k q)
    spill_ceil (pair_bound F pays event hf wt) (tick_total total)
  linarith only [bound]

#print axioms pair_bound
#print axioms tick_total
#print axioms joint_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
