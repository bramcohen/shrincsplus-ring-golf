import Uniform2754IncompleteAreaForwardSweep
import Uniform2754IncompleteAreaWindow
/-!
Packed rows: `n` entries of `S` digits of width `w`, digit `k·S + b` is digit `b` of entry `k`.

`vecSplit`: a packed row is the sum of its entries shifted by `k·S·w`.  `vecRepeat`: an `S`-digit
vector times `ones (S·w) n` repeats it in every entry.  `entryVec`: `Sweep.entry` reads an entry.
`prefixVec`: multiplying by `ones (S·w) n` and keeping `n` entries gives the prefix sums of the
entries, when the sums fit their digits.  `digitSumVec`: `Sweep.digitSum` multiplies digit `b` of
every entry by digit `b` of `U`.  `vecSum`: a sum of packed vectors is the vector of the sums.
-/
namespace Uniform2754.SideEval.Wide.Fwd
open Finset Alias29.Radix
open Uniform2754.SideEval.Wide (vec digit Below)
set_option maxHeartbeats 4000000

variable {w S n : ℕ}

theorem vecEnc (w n : ℕ) (f : ℕ → ℕ) : vec w n f = ∑ j ∈ range n, f j * (2^w)^j := rfl

theorem vecSum {ι : Type*} (t : Finset ι) (f : ι → ℕ → ℕ) :
    vec w n (fun i => ∑ k ∈ t, f k i) = ∑ k ∈ t, vec w n (f k) := by
  simp only [vecEnc,sum_mul]
  exact sum_comm

theorem vecSplit (F : ℕ → ℕ) :
    vec w (n*S) F = ∑ k ∈ range n, vec w S (fun b => F (k*S+b)) * 2^(k*S*w) := by
  induction n with
  | zero => simp [vecEnc]
  | succ n ih =>
    rw [Nat.succ_mul,vecEnc,sum_range_add,←vecEnc,ih,sum_range_succ]
    congr 1
    rw [vecEnc,sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_assoc,←pow_mul,←pow_mul,←pow_add]
    congr 2
    ring

theorem vecRepeat (hw : 0 < w) (hS : 0 < S) (g : ℕ → ℕ) :
    vec w S g * Wide.ones (S*w) n = vec w (n*S) (fun i => g (i % S)) := by
  rw [Wide.onesEq (S*w) n (Nat.mul_pos hS hw),vecSplit,
    show vec (S*w) n (fun _ => 1) = ∑ k ∈ range n, 1*(2^(S*w))^k from rfl,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [one_mul,←pow_mul,mul_comm (S*w) k,←mul_assoc]
  congr 1
  refine Wide.same fun b hb => ?_
  rw [Nat.mul_add_mod_of_lt hb]

theorem entryVec (s : Sweep) (k z : ℕ) :
    s.entry k z = vec s.w s.S (fun b => digit s.w (k*s.S+b) z) := by
  unfold Sweep.entry Sweep.MV Sweep.VW
  rw [Nat.and_two_pow_sub_one_eq_mod,←Wide.vecDigit]
  refine Wide.same fun b _ => ?_
  rw [show k*(s.S*s.w) = (k*s.S)*s.w by ring,Win.Area.digitShr,add_comm]

/-- Prefix sums of the coefficients of a sum against the geometric sum, below `X^n`. -/
theorem triangle (X : ℕ) (E : ℕ → ℕ) (n : ℕ) :
    ∃ R, (∑ k' ∈ range n, E k' * X^k') * (∑ k ∈ range n, X^k) =
      ∑ m ∈ range n, (∑ k' ∈ range (m+1), E k') * X^m + X^n*R := by
  have row (k') (hk : k' < n) : ∑ k ∈ range n, X^(k'+k) =
      ∑ m ∈ Ico k' n, X^m + X^n * ∑ t ∈ range k', X^t := by
    have e1 : ∑ k ∈ range n, X^(k'+k) = ∑ m ∈ Ico k' (k'+n), X^m := by
      rw [sum_Ico_eq_sum_range]
      simp
    have e2 : Ico k' (k'+n) = Ico k' n ∪ Ico n (n+k') := by
      ext m; simp only [mem_Ico,mem_union]; omega
    have e3 : Disjoint (Ico k' n) (Ico n (n+k')) := by
      rw [disjoint_left]; intro m h1 h2; simp only [mem_Ico] at h1 h2; omega
    have e4 : ∑ m ∈ Ico n (n+k'), X^m = X^n * ∑ t ∈ range k', X^t := by
      rw [sum_Ico_eq_sum_range,mul_sum,Nat.add_sub_cancel_left]
      exact sum_congr rfl fun t _ => by rw [pow_add]
    rw [e1,e2,sum_union e3,e4]
  refine ⟨∑ k' ∈ range n, E k' * ∑ t ∈ range k', X^t,?_⟩
  rw [sum_mul]
  have step : ∀ k' ∈ range n, E k' * X^k' * ∑ k ∈ range n, X^k =
      E k' * ∑ m ∈ Ico k' n, X^m + X^n * (E k' * ∑ t ∈ range k', X^t) := by
    intro k' hk
    rw [mul_assoc,mul_sum]
    simp only [←pow_add]
    rw [row k' (mem_range.mp hk)]
    ring
  rw [sum_congr rfl step,sum_add_distrib,←mul_sum]
  congr 1
  simp only [mul_sum,sum_mul]
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.2,x.1⟩) (fun x _ => ⟨x.2,x.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_sigma,mem_range,mem_Ico] at hx ⊢
    omega
  · intro x hx
    simp only [mem_sigma,mem_range,mem_Ico] at hx ⊢
    omega
  · intro x _; rfl
  · intro x _; rfl
  · intro x _; ring

theorem prefixSmall (hS : 0 < S) {k : ℕ} (hk : k+12 ≤ w) (hn : n ≤ 2048)
    (y : ℕ → ℕ) (hy : ∀ i < n*S, y i < 2^k) (i : ℕ) (hi : i < n*S) :
    ∑ k' ∈ range (i/S+1), y (k'*S + i%S) ≤ 2^(k+11) := by
  have hq : i/S < n := by
    rw [Nat.div_lt_iff_lt_mul hS]; exact hi
  have bd : ∀ k' ∈ range (i/S+1), y (k'*S + i%S) ≤ 2^k := by
    intro k' hk'
    have : k'*S + i%S < n*S := by
      have := mem_range.mp hk'
      have h1 : k'*S + i%S < (k'+1)*S := by rw [Nat.succ_mul]; have := Nat.mod_lt i hS; omega
      have h2 : (k'+1)*S ≤ n*S := Nat.mul_le_mul_right _ (by omega)
      omega
    exact (hy _ this).le
  calc ∑ k' ∈ range (i/S+1), y (k'*S + i%S) ≤ ∑ k' ∈ range (i/S+1), 2^k := sum_le_sum bd
    _ = (i/S+1)*2^k := by simp
    _ ≤ 2^11*2^k := Nat.mul_le_mul_right _ (le_trans (by omega : i/S+1 ≤ 2048) (by norm_num))
    _ = 2^(k+11) := by rw [pow_add,mul_comm]

theorem prefixVec (hw : 0 < w) (hS : 0 < S) {k : ℕ} (hk : k+12 ≤ w) (hn : n ≤ 2048)
    (y : ℕ → ℕ) (hy : ∀ i < n*S, y i < 2^k) :
    (vec w (n*S) y * Wide.ones (S*w) n) % 2^(n*(S*w)) =
      vec w (n*S) (fun i => ∑ k' ∈ range (i/S+1), y (k'*S + i%S)) := by
  set X := 2^(S*w)
  let E := fun k' => vec w S (fun b => y (k'*S+b))
  have hY : vec w (n*S) y = ∑ k' ∈ range n, E k' * X^k' := by
    rw [vecSplit]
    refine sum_congr rfl fun k' _ => ?_
    rw [← pow_mul, mul_comm (S*w) k', ← mul_assoc]
  have hO : Wide.ones (S*w) n = ∑ k ∈ range n, X^k := by
    rw [Wide.onesEq (S*w) n (Nat.mul_pos hS hw),vecEnc]
    simp only [one_mul]
    rfl
  -- the prefix sums fit their digits
  have small (i) (hi : i < n*S) : ∑ k' ∈ range (i/S+1), y (k'*S + i%S) < 2^w := by
    have hq : i/S < n := by
      rw [Nat.div_lt_iff_lt_mul hS]; exact hi
    have bd : ∀ k' ∈ range (i/S+1), y (k'*S + i%S) ≤ 2^k := by
      intro k' hk'
      have : k'*S + i%S < n*S := by
        have := mem_range.mp hk'
        have h1 : k'*S + i%S < (k'+1)*S := by rw [Nat.succ_mul]; have := Nat.mod_lt i hS; omega
        have h2 : (k'+1)*S ≤ n*S := Nat.mul_le_mul_right _ (by omega)
        omega
      exact (hy _ this).le
    calc ∑ k' ∈ range (i/S+1), y (k'*S + i%S) ≤ ∑ k' ∈ range (i/S+1), 2^k := sum_le_sum bd
      _ = (i/S+1)*2^k := by simp
      _ ≤ 2^11*2^k := Nat.mul_le_mul_right _ (le_trans (by omega : i/S+1 ≤ 2048) (by norm_num))
      _ = 2^(11+k) := by rw [pow_add]
      _ < 2^w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have target : vec w (n*S) (fun i => ∑ k' ∈ range (i/S+1), y (k'*S + i%S)) =
      ∑ m ∈ range n, (∑ k' ∈ range (m+1), E k') * X^m := by
    rw [vecSplit]
    refine sum_congr rfl fun m _ => ?_
    rw [← pow_mul, mul_comm (S*w) m, ← mul_assoc, ← vecSum]
    congr 1
    refine Wide.same fun b hb => ?_
    rw [show (m*S+b)/S = m by
          rw [Nat.add_comm,Nat.add_mul_div_right _ _ hS,Nat.div_eq_of_lt hb,zero_add],
      Nat.mul_add_mod_of_lt hb]
  obtain ⟨R,hR⟩ := triangle X E n
  rw [hY,hO,hR,target,show 2^(n*(S*w)) = X^n by rw [mul_comm,pow_mul],
    Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  rw [←target]
  have := Wide.vecBound (w := w) (n := n*S) (f := fun i => ∑ k' ∈ range (i/S+1), y (k'*S + i%S))
    small
  rw [show X^n = 2^(n*S*w) by rw [← pow_mul]; ring_nf]
  exact this

theorem digitOf (hw : 0 < w) {u : ℕ → ℕ} (hu : ∀ b < S, u b < 2^w) {b : ℕ} (hb : b < S) :
    (vec w S u >>> (b*w)) &&& (2^w-1) = u b := by
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  exact Wide.digitVec (fun j hj => hu j hj) hb

theorem maskOne (hw : 0 < w) {b : ℕ} (hb : b < S) :
    (2^w-1) <<< (b*w) = vec w S (fun i => if i = b then 2^w-1 else 0) := by
  rw [vecEnc,Nat.shiftLeft_eq]
  simp only [ite_mul,zero_mul]
  rw [sum_ite_eq' (range S) b,if_pos (mem_range.mpr hb),←pow_mul,mul_comm b w]

theorem maskRepeat (hw : 0 < w) (hS : 0 < S) {b : ℕ} (hb : b < S) :
    ((2^w-1) <<< (b*w)) * Wide.ones (S*w) n =
      vec w (n*S) (fun i => if i % S = b then 2^w-1 else 0) := by
  rw [maskOne hw hb,vecRepeat hw hS]

theorem pickDigit (hw : 0 < w) (hS : 0 < S) {x : ℕ → ℕ} (hx : ∀ i < n*S, x i < 2^w)
    {b : ℕ} (hb : b < S) :
    vec w (n*S) x &&& (((2^w-1) <<< (b*w)) * Wide.ones (S*w) n) =
      vec w (n*S) (fun i => if i % S = b then x i else 0) := by
  have h2 : 0 < 2^w := by positivity
  rw [maskRepeat hw hS hb,Wide.band hx (fun i _ => by split <;> omega)]
  refine Wide.same fun i hi => ?_
  split
  · rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt (hx i hi)
  · exact Nat.and_zero _

theorem digitSumVec (s : Sweep) (hw : 0 < s.w) (hS : 0 < s.S) {n : ℕ} {x u : ℕ → ℕ}
    (hx : ∀ i < n*s.S, x i < 2^s.w) (hu : ∀ b < s.S, u b < 2^s.w) (a : ℕ → ℕ) :
    ∀ b ≤ s.S, s.digitSum (vec s.w (n*s.S) x) (vec s.w s.S u) (Wide.ones (s.S*s.w) n) b
        (vec s.w (n*s.S) a) =
      vec s.w (n*s.S) (fun i => a i + if i % s.S < b then u (i % s.S) * x i else 0) := by
  intro b
  induction b generalizing a with
  | zero =>
    intro _
    simp [Sweep.digitSum]
  | succ b ih =>
    intro hb
    rw [Sweep.digitSum,digitOf hw hu (by omega),pickDigit hw hS hx (by omega),Wide.times,Wide.plus,
      ih _ (by omega)]
    refine Wide.same fun i _ => ?_
    have := Nat.mod_lt i hS
    by_cases h1 : i % s.S = b
    · rw [if_pos h1,if_neg (by omega),if_pos (by omega),h1]; ring
    · rw [if_neg h1]
      by_cases h2 : i % s.S < b
      · rw [if_pos h2,if_pos (by omega)]; ring
      · rw [if_neg h2,if_neg (by omega)]; ring

theorem digitSumFull (s : Sweep) (hw : 0 < s.w) (hS : 0 < s.S) {n : ℕ} {x u : ℕ → ℕ}
    (hx : ∀ i < n*s.S, x i < 2^s.w) (hu : ∀ b < s.S, u b < 2^s.w) :
    s.digitSum (vec s.w (n*s.S) x) (vec s.w s.S u) (Wide.ones (s.S*s.w) n) s.S 0 =
      vec s.w (n*s.S) (fun i => u (i % s.S) * x i) := by
  have z : (0:ℕ) = vec s.w (n*s.S) (fun _ => 0) := by simp [vecEnc]
  rw [z,digitSumVec s hw hS hx hu _ s.S le_rfl]
  exact Wide.same fun i _ => by rw [if_pos (Nat.mod_lt i hS),zero_add]

/-- The rounded fee of one digit. -/
def feeDigit (c : ℕ × ℕ) (shift u v : ℕ) := (c.1*v + c.2*(u*v) + (2^shift-1)) / 2^shift

theorem feeValLt (s : Sweep) {e v U : ℕ}
    (coefOK : (s.coef e).1 + (s.coef e).2*(2^s.len-1) ≤ 2^(s.shift+10))
    (xb : v < 2^s.work) (ub : U < 2^s.len) :
    (s.coef e).1*v + (s.coef e).2*(U*v) + (2^s.shift-1) < 2^(s.work+10+s.shift) := by
  have c : (s.coef e).1 + (s.coef e).2*U ≤ 2^(s.shift+10) :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show U ≤ 2^s.len-1 by omega)) _)
      coefOK
  have eq : (s.coef e).1*v + (s.coef e).2*(U*v) = v*((s.coef e).1 + (s.coef e).2*U) := by
    ring
  rw [eq]
  have m := Nat.mul_le_mul (show v ≤ 2^s.work-1 by omega) c
  have p2 : 2^(s.work+10+s.shift) = 2^s.work*2^(s.shift+10) := by
    rw [←pow_add]; congr 1; omega
  have p4 : 0 < 2^s.work := by positivity
  have p5 : 2^s.shift ≤ 2^(s.shift+10) := Nat.pow_le_pow_right (by decide) (by omega)
  have p6 : 2^(s.shift+10) ≤ 2^s.work*2^(s.shift+10) := Nat.le_mul_of_pos_left _ p4
  have p7 : (2^s.work-1)*2^(s.shift+10) = 2^s.work*2^(s.shift+10) - 2^(s.shift+10) := by
    rw [Nat.sub_mul,one_mul]
  rw [p2]
  have p1 : 0 < 2^s.shift := by positivity
  omega

theorem feeDigitLt (s : Sweep) {e v U : ℕ}
    (coefOK : (s.coef e).1 + (s.coef e).2*(2^s.len-1) ≤ 2^(s.shift+10))
    (xb : v < 2^s.work) (ub : U < 2^s.len) :
    feeDigit (s.coef e) s.shift U v < 2^(s.work+10) := by
  unfold feeDigit
  rw [Nat.div_lt_iff_lt_mul (by positivity),←pow_add]
  exact feeValLt s coefOK xb ub

theorem costRowVec (s : Sweep) (hw : 0 < s.w) (hS : 0 < s.S) (room : s.work+10+s.shift ≤ s.w)
    {e n : ℕ} {x : ℕ → ℕ} (hx : ∀ i < n*s.S, x i < 2^s.work)
    {u : ℕ → ℕ} (hU : s.unitsAt e = vec s.w s.S u) (hu : ∀ b < s.S, u b < 2^s.len)
    (hlen : s.len ≤ s.w)
    (coefOK : (s.coef e).1 + (s.coef e).2*(2^s.len-1) ≤ 2^(s.shift+10)) :
    s.costRow e n (vec s.w (n*s.S) x) =
      if s.m ≤ (decodeS e).1 then
        vec s.w (n*s.S) (fun i => feeDigit (s.coef e) s.shift (u (i % s.S)) (x i)) else 0 := by
  have hwk : s.work ≤ s.w := by omega
  have hx' (i) (hi : i < n*s.S) : x i < 2^s.w :=
    (hx i hi).trans_le (Nat.pow_le_pow_right (by decide) hwk)
  have hu' (b) (hb : b < s.S) : u b < 2^s.w :=
    (hu b hb).trans_le (Nat.pow_le_pow_right (by decide) hlen)
  unfold Sweep.costRow
  by_cases hm : s.m ≤ (decodeS e).1
  · rw [if_pos hm,show Nat.ble s.m (decodeS e).1 = true from Nat.ble_eq.mpr hm]
    simp only [cond]
    rw [hU,show Sweep.VW s = s.S*s.w from rfl,digitSumFull s hw hS hx' hu',Wide.times,
      Wide.times,Wide.plus]
    have val (i) (hi : i < n*s.S) :
        (s.coef e).1*x i + (s.coef e).2*(u (i % s.S)*x i) + (2^s.shift-1) <
          2^(s.work+10+s.shift) :=
      feeValLt s coefOK (hx i hi) (hu (i % s.S) (Nat.mod_lt _ hS))
    rw [Wide.roundUpEq hw (by omega) val]
    rfl
  · rw [if_neg hm,show Nat.ble s.m (decodeS e).1 = false from by
      rw [Bool.eq_false_iff]; intro h; exact hm (Nat.ble_eq.mp h)]
    rfl

end Uniform2754.SideEval.Wide.Fwd
