import Alias29ExternalAll
import RootFundCompare
namespace Short2755.Primary.RootGame.Alias29.External.Search
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.CodeW
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch RetryBudget

def bare : Mask (Fin 512) := ⟨∅,∅,∅,∅,by simp,by simp,by simp,by simp,Fintype.card_fin _⟩
theorem anyPlace (p : Place) : p ∈ bare.allowed := by
  simp [Mask.allowed,Census.keep,bare]
theorem bare_total : bare.mass = 29*2826625351680 := by
  rw [←bare.sumTickets]
  simp only [Mask.ticket,anyPlace,if_true,_root_.Alias29.raw_total,Fintype.card_fin]
theorem fullPrice : odds bare = Alt131.acc := by
  unfold odds
  rw [bare_total]
  simp only [Ticket,_root_.Alias29.Digest.Route,Ranks,Fintype.card_prod,Fintype.card_fin]
  decide +kernel

variable (u : Key)
theorem inclusive (x : Answer) (h : check u.m u.t x) : check bare u.t x := by
  unfold check at *
  split at h
  next e =>
    rw [dif_pos e]
    simp only [decide_eq_true_eq,anyPlace,true_and] at *
    exact h.2
  · contradiction
theorem tight : 1/120000 ≤ odds u.m ∧ odds bare - odds u.m ≤ odds bare * RetryBudget.D := by
  have l : Alt131.acc*(1-RetryBudget.D) ≤ odds u.m := by
    unfold odds
    simp only [Ticket,_root_.Alias29.Digest.Route,Ranks,Fintype.card_prod,Fintype.card_fin]
    refine le_trans (b:=(((29*2826571050756:ℕ):ℚ)*copies*
        (((64*(2^46))*(255^15):ℕ):ℚ)/2^256)) (by decide +kernel) ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u.m.minimum) (by positivity)) (by positivity))
      (by positivity)
  rw [fullPrice]
  exact ⟨le_trans (by decide +kernel) l,by linarith only [l]⟩

variable {S : Type} (update : S → Answer → Option S)
/-- None denotes a cache hit. A new rejection costs one slot and may change the cache. -/
def next (s : S) (k : ℕ) (x : Answer) : S × ℕ :=
  if check bare u.t x then
    match update s x with
    | none => (s,k+1)
    | some z => (z,k)
  else (s,k+1)
def scan (f : Answer → ℚ) : ℕ → S → ℕ → ℚ
  | 0,_,_ => 0
  | _+1,_,0 => 0
  | n+1,s,k+1 => umean Answer fun x =>
      (if check u.m u.t x then f x else 0) +
      (if check u.m u.t x then 0 else
        scan f n (next u update s k x).1 (next u update s k x).2)
def prob := scan u update (fun _ => 1)
theorem nonnegative (n : ℕ) (s : S) (k : ℕ) : 0 ≤ prob u update n s k := by
  unfold prob
  induction n generalizing s k with
  | zero => rw [scan]
  | succ n ih =>
    cases k with
    | zero => rw [scan]
    | succ k =>
      rw [scan]
      apply umean_nonneg
      intro x
      split
      · norm_num
      · exact add_nonneg le_rfl (ih _ _)

theorem lower (n : ℕ) (s : S) (k : ℕ) : 1-loss n k ≤ prob u update n s k := by
  induction n generalizing k s with
  | zero =>
    refine le_trans ?_ (nonnegative _ _ _ _ _)
    rw [loss,pow_zero]
    exact sub_nonpos.mpr (le_add_of_nonneg_right
      (pow_nonneg (by decide +kernel : 0 ≤ RetryBudget.D) _))
  | succ n ih =>
    cases k with
    | zero =>
      refine le_trans ?_ (nonnegative _ _ _ _ _)
      rw [loss,pow_zero]
      exact sub_nonpos.mpr (le_add_of_nonneg_left
        (pow_nonneg (by decide +kernel : 0 ≤ RetryBudget.R) _))
    | succ k =>
      let a := 1-loss n (k+1)
      let b := 1-loss n k
      have ba : b ≤ a := by
        unfold b a loss
        exact sub_le_sub_left (add_le_add le_rfl
          (pow_le_pow_of_le_one (by decide +kernel) (by decide +kernel) (Nat.le_succ _))) _
      unfold prob
      rw [scan]
      refine le_trans (b:=umean Answer fun x =>
        (a + (b-a)*(if check bare u.t x then 1 else 0)) +
          (1-b)*(if check u.m u.t x then 1 else 0)) ?_ ?_
      · rw [umean_add,umean_add,umean_const,umean_mul_left,umean_mul_left,unit,unit]
        have z := RetryBudget.step n k _ _ (tight u).1 (tight u).2
        dsimp only [a,b]
        linarith only [z]
      apply umean_mono
      intro x
      by_cases h : check u.m u.t x
      · simp only [if_pos h,if_pos (inclusive u x h)]
        apply le_of_eq; ring
      simp only [if_neg h,mul_zero,add_zero,zero_add]
      unfold next
      split
      · rw [mul_one,add_sub_cancel]
        cases update s x
        · exact ba.trans (ih s (k+1))
        · exact ih _ _
      · rw [mul_zero,add_zero]
        exact ih s (k+1)

theorem batch (s : S) (n : ℕ) (hn : n ≤ 2^41) :
    1 - (prob u update (2^26) s 26)^n ≤ 1/2^348 := by
  have z : 1-prob u update (2^26) s 26 ≤ 1/2^389 :=
    (sub_le_comm.mp (lower u update (2^26) s 26)).trans RetryBudget.perRequest
  exact sub_le_comm.mp (AllRows.many _ n (nonnegative _ _ _ _ _) z hn)
#print axioms batch
end
end Short2755.Primary.RootGame.Alias29.External.Search

-- rss41004
