import Uniform2754LightEvalCached
import Uniform2754ChainRadiusProofJointLaneCore

/-! UNTESTED. Separate the rank-dependent sleep coefficient from
the mask sum for every due count, including positive counts. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Reuse WideFinal
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000

theorem sleep_core {q b s A p t D k a c : ℕ} (hs : s+b ≤ q) (ht : t ≤ p)
    (hk : k ≤ D) (hot : t+k ≤ A) (cold : A+(p-t)+(D-k) ≤ b) (hp : p+D ≤ b)
    (ha : a ≤ q-s-b) (hc : c ≤ s+p) (d : Fin 4) (r j : ℕ) :
    let z := neutral q d s r b A p t c
    sleepy (bare z.ctx.active) (tailSleep z D k a) (z.ctx.recent-k-a) j *
      2048^(4*q-(D+a+tailSleep z D k a)) =
      laneCore q (b-A-(p-t)-(D-k)) (D+a) c j := by
  intro z
  have age : z.ctx.recent = q-b+p-c+(A-t) := by
    change q-c-(q-s-p)+(q-s-b+A-t) = _
    omega
  have dark : z.ctx.dark = q-c := rfl
  have active : z.ctx.active = c := rfl
  have nap : tailSleep z D k a = q-c-(D+a) := by
    unfold tailSleep
    rw [dark, age]
    omega
  have tag : z.ctx.recent-k-a = q-c-(D+a)-(b-A-(p-t)-(D-k)) := by rw [age]; omega
  rw [active, nap, tag, laneCore, show 4*q-(D+a+(q-c-(D+a))) = 3*q+c by omega]
  split
  · rename_i h6
    rw [whenHigh h6]
    split
    · rw [mul_assoc (denominator 0), ← pow_add, show q-c-(D+a)+(3*q+c) = 4*q-(D+a) by omega]
    · rw [zero_mul]
  · rfl

def coreRow (r q : ℕ) (d : Fin 4) (m : Mask) (b s p D gap c : ℕ) (w : Mask → ℕ) :=
  ∑ a ∈ range (q-s-b+1), ∑ j ∈ range (q+1),
    joinedGroup r q d b (laneLimit q (s+p)) m D j a w *
      (D.factorial * (q-s-b).descFactorial a) * laneCore q gap (D+a) c j

theorem evalJoinedRow_core {q b s A p t D k c : ℕ} (hs : s+b ≤ q) (ht : t ≤ p)
    (hk : k ≤ D) (hot : t+k ≤ A) (cold : A+(p-t)+(D-k) ≤ b) (hp : p+D ≤ b)
    (hc : c ≤ s+p) (d : Fin 4) (r : ℕ) (m : Mask) (w : Mask → ℕ) :
    evalJoinedRow r (neutral q d s r b A p t c) q d b m D k w =
      coreRow r q d m b s p D (b-A-(p-t)-(D-k)) c w := by
  let z := neutral q d s r b A p t c
  have extra : z.ctx.extra = q-s-b := by
    change q-s-p-(b-p) = _
    omega
  have lim : z.limit = laneLimit q (s+p) := by
    change laneLimit q (q-(q-s-p)) = _
    rw [show q-(q-s-p) = s+p by omega]
  unfold z at extra lim
  simp only [evalJoinedRow, lightSumTo_eq, lanePay_eq, sleepAt_eq, extra, lim, coreRow]
  refine sum_congr rfl fun a ha => sum_congr rfl fun j _ => ?_
  rw [← sleep_core hs ht hk hot cold hp (Nat.le_of_lt_succ (mem_range.mp ha)) hc d r j]
  ac_rfl

#print axioms evalJoinedRow_core
def coreBase (q : ℕ) (d : Fin 4) (m : Mask) (r b s p y D gap : ℕ) :=
  ∑ c ∈ range (s+p+1), coreRow r q d m b s p D gap c
    (fun v => directRank (2^500) s v p y c)

def coreFee (R q : ℕ) (d : Fin 4) (m : Mask) (r b s p y D gap : ℕ) :=
  let v := coreBase q d m r b s p y D gap
  v * R + if v = 0 then 0 else feeDen q

/-- The cold gap is the only dependence on A and k after fixing
the rank argument y. In particular a zero base pays no rounding tick. -/
theorem feeUpper_core {q b s A p t D k : ℕ} (hs : s+b ≤ q) (ht : t ≤ p)
    (hk : k ≤ D) (hot : t+k ≤ A) (cold : A+(p-t)+(D-k) ≤ b) (hp : p+D ≤ b)
    (R : ℕ) (d : Fin 4) (m : Mask) (r : ℕ) (bit : Bool) :
    feeUpper R q d m r b s A p t bit D k =
      coreFee R q d m r b s p (if bit then t else t-1) D (b-A-(p-t)-(D-k)) := by
  have base : evalJoinedBase q d m r b s A p t bit D k =
      coreBase q d m r b s p (if bit then t else t-1) D (b-A-(p-t)-(D-k)) := by
    rw [evalJoinedBase, lightSumTo_eq, min_eq_right (show s+p ≤ q by omega), coreBase]
    refine sum_congr rfl fun c hc => ?_
    exact evalJoinedRow_core hs ht hk hot cold hp (Nat.le_of_lt_succ (mem_range.mp hc)) d r m _
  rw [← evalJoinedFee_eq, evalJoinedFee, coreFee]
  simp only [base]

#print axioms feeUpper_core
/-- At high rank only sleep index zero remains, and the power
no longer depends on the rank. -/
def highRow (r q : ℕ) (d : Fin 4) (m : Mask) (b s p D : ℕ) (w : Mask → ℕ) :=
  ∑ a ∈ range (q-s-b+1),
    joinedGroup r q d b (laneLimit q (s+p)) m D 0 a w *
      (D.factorial * (q-s-b).descFactorial a) * (denominator 0 * 2048^(4*q-(D+a)))

theorem coreRow_high (r q : ℕ) (d : Fin 4) (m : Mask) (b s p D gap c : ℕ)
    (w : Mask → ℕ) (hc : 6 ≤ c) :
    coreRow r q d m b s p D gap c w = highRow r q d m b s p D w := by
  unfold coreRow highRow
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos q))]
  · simp only [laneCore, if_pos hc, if_true]
  · intro j _ hj
    simp only [laneCore, if_pos hc, if_neg hj, mul_zero]

theorem highRow_sum (r q : ℕ) (d : Fin 4) (m : Mask) (b s p D : ℕ)
    (S : Finset ℕ) (w : ℕ → Mask → ℕ) :
    ∑ c ∈ S, highRow r q d m b s p D (w c) =
      highRow r q d m b s p D (fun v => ∑ c ∈ S, w c v) := by
  unfold highRow
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_mul, ← sum_mul]
  simp only [joinedGroupEq, sum_mul]
  rw [sum_comm (s := S)]

/-- Keep ranks 0 through 5 individually and perform a single joined
group evaluation per extra index for the entire remaining rank tail. -/
theorem coreBase_split (q : ℕ) (d : Fin 4) (m : Mask) (r b s p y D gap : ℕ) :
    coreBase q d m r b s p y D gap =
      (∑ c ∈ range (min 6 (s+p+1)), coreRow r q d m b s p D gap c
        (fun v => directRank (2^500) s v p y c)) +
      highRow r q d m b s p D
        (fun v => ∑ c ∈ Ico 6 (s+p+1), directRank (2^500) s v p y c) := by
  let f := fun c => coreRow r q d m b s p D gap c
    (fun v => directRank (2^500) s v p y c)
  have lo : (range (s+p+1)).filter (fun c => c < 6) = range (min 6 (s+p+1)) := by
    ext c
    simp only [mem_filter, mem_range]
    omega
  have hi : (range (s+p+1)).filter (fun c => ¬ c < 6) = Ico 6 (s+p+1) := by
    ext c
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  have split := sum_filter_add_sum_filter_not (range (s+p+1)) (fun c => c < 6) f
  rw [lo, hi] at split
  refine split.symm.trans (congrArg ((∑ c ∈ range (min 6 (s+p+1)), f c) + ·) ?_)
  rw [← highRow_sum r q d m b s p D (Ico 6 (s+p+1))
    (fun c v => directRank (2^500) s v p y c)]
  exact sum_congr rfl fun c hc => coreRow_high r q d m b s p D gap c _ (mem_Ico.mp hc).1

#print axioms coreBase_split
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
