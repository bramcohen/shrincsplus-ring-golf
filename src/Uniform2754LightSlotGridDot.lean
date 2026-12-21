import Uniform2754LightTriIndex
import Uniform2754LightSlotGridBridge
import Uniform2754LightSlotRuns
import Uniform2754LightTriEncode
import Uniform2754LightPackedProfiles

/-! UNTESTED. Reverse the 81-term convolution sum so that it visits
arrival lanes in order. Only the lower triangle contributes. -/
namespace Uniform2754.LightSlotGrid
open Finset Uniform2754.LightSlotRuns Uniform2754.LightTriEncode
open Uniform2754.LightPackedProfiles Uniform2754.LightKronecker
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate.ArrivalExpansion
open Short2755.Primary.RootGame.Alias29.Reentry.Paired (Window)
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse (incomingWord)
set_option maxHeartbeats 2000000

theorem run_conv (M m : ℕ) (hm : m < M) (c : ℕ → ℕ) (hc : ∀ i, 81 ≤ i → c i = 0)
    (a : ℕ → ℕ → ℕ) :
    conv c (runDigits M a) (80+81*m) = ∑ j ∈ range 81, c (80-j) * a m j := by
  rw [conv_profile 81 M (by decide) c _ hc m hm, ← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  change c (81-1-j) * runDigits M a (81*m+(81-1-(81-1-j))) = c (80-j) * a m j
  have eq : 81-1-(81-1-j) = j := by omega
  rw [eq, runDigits, if_pos (by omega), show (81*m+j)/81 = m by omega,
    show (81*m+j)%81 = j by omega]

theorem dot_incoming (u b : ℕ) (w : Window) (c : ℕ → ℕ)
    (hc : slotCount (groups w u b 16) ≤ 16) :
    (∑ j ∈ range 81, c (80-j) * lanes (rates (groups w u b 16)) j) =
      ∑ n ∈ range 9, ∑ e ∈ range (n+1),
        c (80-(9*n+e)) * incomingWord u b 16 w (e+17*(n-e)) := by
  rw [show (81:ℕ) = 9*9 from rfl, flatten9]
  refine sum_congr rfl fun n hn => ?_
  have hn' := mem_range.mp hn
  let term := fun e => c (80-(9*n+e)) * lanes (rates (groups w u b 16)) (9*n+e)
  have trim : (∑ e ∈ range (n+1), term e) = ∑ e ∈ range 9, term e := by
    refine sum_subset (range_mono (by omega : n+1 ≤ 9)) ?_
    intro e he outside
    have he' := mem_range.mp he
    have hne : ¬ e < n+1 := fun h => outside (mem_range.mpr h)
    unfold term
    rw [lanes, if_neg (by omega), mul_zero]
  change (∑ e ∈ range 9, term e) = _
  rw [← trim]
  refine sum_congr rfl fun e he => ?_
  unfold term
  rw [grid_incoming u b w hc n e hn' (Nat.le_of_lt_succ (mem_range.mp he))]

theorem conv_incoming (M m u b : ℕ) (hm : m < M) (ws : ℕ → Window)
    (c : ℕ → ℕ) (hc : ∀ i, 81 ≤ i → c i = 0)
    (size : slotCount (groups (ws m) u b 16) ≤ 16) :
    conv c (runDigits M (fun i => lanes (rates (groups (ws i) u b 16)))) (80+81*m) =
      ∑ n ∈ range 9, ∑ e ∈ range (n+1),
        c (80-(9*n+e)) * incomingWord u b 16 (ws m) (e+17*(n-e)) := by
  rw [run_conv M m hm c hc]
  exact dot_incoming u b (ws m) c size

#print axioms conv_incoming

private theorem table_le_mass (xs : Rates) (n e : ℕ) : table xs n e ≤ mass xs := by
  induction xs generalizing n e with
  | nil =>
    simp only [table, mass]
    split <;> decide
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    simp only [table, nextTable, mass]
    rw [Nat.add_right_comm (mass xs)]
    refine Nat.add_le_add (Nat.add_le_add (ih n e) (Nat.mul_le_mul_left _ ?_))
      (Nat.mul_le_mul_left _ ?_)
    · split
      · exact ih _ _
      · exact Nat.zero_le _
    · split
      · exact ih _ _
      · exact Nat.zero_le _

theorem lanes_le_mass (xs : Rates) (i : ℕ) : lanes xs i ≤ mass xs := by
  unfold lanes
  split
  · exact table_le_mass xs _ _
  · exact Nat.zero_le _

/-- Bound every convolution digit, including those between selected profiles.
Only the sum of the 81 contracted coefficients and a uniform bound on
the arrival mass are needed. -/
theorem conv_le_mass (M A : ℕ) (xs : ℕ → Rates) (c : ℕ → ℕ)
    (hc : ∀ i, 81 ≤ i → c i = 0) (ha : ∀ m < M, mass (xs m) ≤ A) (r : ℕ) :
    conv c (runDigits M (fun m => lanes (xs m))) r ≤ (∑ i ∈ range 81, c i) * A := by
  have bound (j : ℕ) : runDigits M (fun m => lanes (xs m)) j ≤ A := by
    unfold runDigits
    split
    · exact (lanes_le_mass _ _).trans (ha (j/81) (by omega))
    · exact Nat.zero_le _
  have support : (∑ i ∈ range (r+1), c i) ≤ ∑ i ∈ range 81, c i := by
    rcases le_total (r+1) 81 with small | large
    · exact sum_le_sum_of_subset_of_nonneg (range_mono small) (fun _ _ _ => Nat.zero_le _)
    · exact (sum_subset (f := c) (range_mono large) (fun i _ hi =>
        hc i (by simpa using hi))).symm.le
  rw [conv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine le_trans ?_ (Nat.mul_le_mul_right A support)
  rw [sum_mul]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left (c i) (bound (r-i))

theorem conv_no_carry (M A B : ℕ) (xs : ℕ → Rates) (c : ℕ → ℕ)
    (hc : ∀ i, 81 ≤ i → c i = 0) (ha : ∀ m < M, mass (xs m) ≤ A)
    (budget : (∑ i ∈ range 81, c i) * A < B) :
    ∀ r, conv c (runDigits M (fun m => lanes (xs m))) r < B :=
  fun r => (conv_le_mass M A xs c hc ha r).trans_lt budget

#print axioms conv_no_carry

open Alias29.Radix

/-- At digit r only arrivals in the last 81 positions can contribute. -/
def arrivalBand (a : ℕ → ℕ) (r : ℕ) :=
  ∑ i ∈ range (r+1), if r-i < 81 then a i else 0

theorem conv_le_band (c a : ℕ → ℕ) (C : ℕ)
    (hc : ∀ i, 81 ≤ i → c i = 0) (bound : ∀ i < 81, c i ≤ C) (r : ℕ) :
    conv c a r ≤ C * arrivalBand a r := by
  rw [conv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← sum_range_reflect,
    arrivalBand, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h := mem_range.mp hi
  change c (r-i) * a (r-(r-i)) ≤ C * (if r-i < 81 then a i else 0)
  rw [show r-(r-i) = i by omega]
  split
  · exact Nat.mul_le_mul_right _ (bound (r-i) (by omega))
  · rw [hc (r-i) (by omega), zero_mul, mul_zero] <;> exact le_rfl

theorem conv_lt_guard (c a : ℕ → ℕ) (C g : ℕ)
    (hc : ∀ i, 81 ≤ i → c i = 0) (bound : ∀ i < 81, c i ≤ C)
    (budget : ∀ r, C * arrivalBand a r < 2^g) (r : ℕ) :
    conv c a r < 2^g :=
  (conv_le_band c a C hc bound r).trans_lt (budget r)

theorem shifted_digit_at (L width g : ℕ) (hg : g < width)
    (c a : ℕ → ℕ) (M m : ℕ) (hm : m < M)
    (hc : ∀ i, L ≤ i → c i = 0) (ha : ∀ i, L*M ≤ i → a i = 0)
    (h : ∀ r, conv c a r < 2^g) :
    ((encode (2^width) L c * encode (2^width) (L*M) a) >>> (width*(L-1))) /
      (2^(L*width))^m % 2^g = conv c a (L-1+L*m) := by
  let B : ℕ := 2^width
  have big (r : ℕ) : conv c a r < B :=
    (h r).trans (Nat.pow_lt_pow_right (by decide : 1 < 2) hg)
  have pos : 0 < B := by unfold B; positivity
  have hmul := Nat.mul_le_mul_left L hm.le
  have read := kronecker_digit B L (L*M) pos c a hc ha big (L-1+L*m) (by omega)
  have digit (v i : ℕ) : unpack B v i = v / B^i % B := by
    induction i generalizing v with
    | zero => simp [unpack]
    | succ i ih => rw [unpack, ih, Nat.div_div_eq_div_mul, pow_succ']
  rw [digit] at read
  have denom : (2:ℕ)^(width*(L-1)) * (2^(L*width))^m = B^(L-1+L*m) := by
    rw [pow_add, pow_mul B L m]
    unfold B
    rw [← pow_mul (2:ℕ) width (L-1), ← pow_mul (2:ℕ) width L, Nat.mul_comm L width]
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, denom,
    ← Nat.mod_mod_of_dvd _ (show (2:ℕ)^g ∣ B from Nat.pow_dvd_pow 2 hg.le),
    read, Nat.mod_eq_of_lt (h (L-1+L*m))]

#print axioms shifted_digit_at

/-- Recover a single dot product from a concatenation of profiles.
The caller supplies the layout by choosing the field count and order. -/
theorem shifted_fields (L width g M m : ℕ) (hL : 0 < L) (hg : g < width) (hm : m < M)
    (c : ℕ → ℕ) (a : ℕ → ℕ → ℕ) (hc : ∀ i, L ≤ i → c i = 0)
    (h : ∀ r, conv c (fieldDigits L M a) r < 2^g) :
    ((encode (2^width) L c * encode (2^width) (L*M) (fieldDigits L M a)) >>>
      (width*(L-1))) / (2^(L*width))^m % 2^g =
        ∑ j ∈ range L, c (L-1-j) * a m j := by
  rw [shifted_digit_at L width g hg c _ M m hm hc (fieldDigits_zero L M a) h,
    conv_profile L M hL c _ hc m hm, ← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have lt := mem_range.mp hj
  have lim : L*m+j < L*M := by
    have next := Nat.mul_le_mul_left L (show m+1 ≤ M from hm)
    rw [Nat.mul_succ] at next
    omega
  change c (L-1-j) * fieldDigits L M a (L*m+(L-1-(L-1-j))) = c (L-1-j) * a m j
  rw [show L-1-(L-1-j) = j by omega, fieldDigits, if_pos lim, Nat.add_comm (L*m) j,
    Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt lt, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]

#print axioms shifted_fields

/-- Read the selected product digit after discarding the first 80 lanes.
The bound holds for all convolution entries, including cross terms. -/
theorem shifted_digit (c a : ℕ → ℕ) (M m : ℕ) (hm : m < M)
    (hc : ∀ i, 81 ≤ i → c i = 0) (ha : ∀ i, 81*M ≤ i → a i = 0)
    (h : ∀ r, conv c a r < 2^351) :
    ((encode (2^352) 81 c * encode (2^352) (81*M) a) >>> (352*80)) /
      (2^(81*352))^m % 2^351 = conv c a (80+81*m) := by
  exact shifted_digit_at 81 352 351 (by decide) c a M m hm hc ha h

#print axioms conv_lt_guard
#print axioms shifted_digit

private theorem block_sum_le (M A : ℕ) (xs : ℕ → Rates) (ha : ∀ m < M, (∑ i ∈ range 81, lanes (xs m) i) ≤ A)
    (m : ℕ) :
    (∑ j ∈ range 81, runDigits M (fun i => lanes (xs i)) (81*m+j)) ≤ A := by
  by_cases hm : m < M
  · refine le_trans ?_ (ha m hm)
    refine sum_le_sum fun j hj => ?_
    have h := mem_range.mp hj
    change runDigits M (fun i => lanes (xs i)) (81*m+j) ≤ lanes (xs m) j
    rw [runDigits, if_pos (by omega), show (81*m+j)/81 = m by omega,
      show (81*m+j)%81 = j by omega] <;> exact le_rfl
  · have z : ∀ j ∈ range 81, runDigits M (fun i => lanes (xs i)) (81*m+j) = 0 :=
      fun j _ => runDigits_zero _ _ _ (by omega)
    rw [sum_eq_zero z]
    exact Nat.zero_le _

/-- A window of 81 consecutive digits meets at most two adjacent profiles. -/
theorem band_le_two_sum (M A : ℕ) (xs : ℕ → Rates) (ha : ∀ m < M, (∑ i ∈ range 81, lanes (xs m) i) ≤ A)
    (r : ℕ) : arrivalBand (runDigits M (fun i => lanes (xs i))) r ≤ A+A := by
  let k := r/81-1
  let a := runDigits M (fun i => lanes (xs i))
  let f := fun i => if r-i < 81 then a i else 0
  have head : (∑ i ∈ range (81*k), f i) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have lt := mem_range.mp hi
    unfold f
    rw [if_neg (by unfold k at lt; omega)]
  change (∑ i ∈ range (r+1), f i) ≤ A+A
  have len : r+1 ≤ 81*k+(81+81) := by unfold k; omega
  refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono len)
    (fun i _ _ => Nat.zero_le (f i))) ?_
  rw [sum_range_add, head, zero_add, sum_range_add]
  apply Nat.add_le_add
  · refine le_trans ?_ (block_sum_le M A xs ha k)
    refine sum_le_sum fun i _ => ?_
    unfold f a
    split <;> first | exact le_rfl | exact Nat.zero_le _
  · refine le_trans ?_ (block_sum_le M A xs ha (k+1))
    refine sum_le_sum fun i _ => ?_
    change f (81*k+(81+i)) ≤ a (81*(k+1)+i)
    rw [show 81*(k+1)+i = 81*k+(81+i) by omega]
    unfold f a
    split <;> first | exact le_rfl | exact Nat.zero_le _

open Finset

def rowMass (xs : Rates) (n : ℕ) := ∑ e ∈ range (n+1), table xs n e
def prefixMass (xs : Rates) (d : ℕ) := ∑ n ∈ range (d+1), rowMass xs n

private theorem row_zero (xs : Rates) : rowMass xs 0 = 1 := by
  induction xs with
  | nil => simp [rowMass, table]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    simpa [rowMass, table, nextTable] using ih

private theorem row_succ (xs : Rates) (a b n : ℕ) :
    rowMass ((a,b)::xs) (n+1) = rowMass xs (n+1) + (a+b) * rowMass xs n := by
  have early : (∑ e ∈ range (n+1+1),
      if 0 < e then table xs n (e-1) else 0) = rowMass xs n := by
    rw [sum_range_succ']
    simp [rowMass]
  have late : (∑ e ∈ range (n+1+1),
      if e < n+1 then table xs n e else 0) = rowMass xs n := by
    rw [sum_range_succ]
    simp only [lt_self_iff_false, if_false, add_zero]
    exact sum_congr rfl fun e h => if_pos (mem_range.mp h)
  unfold rowMass
  simp only [table, nextTable, Nat.add_sub_cancel, sum_add_distrib, ← mul_sum]
  rw [early, late, add_mul, add_assoc] <;> rfl

theorem prefix_step (xs : Rates) (a b d : ℕ) :
    prefixMass ((a,b)::xs) (d+1) = prefixMass xs (d+1) + (a+b)*prefixMass xs d := by
  unfold prefixMass
  rw [sum_range_succ', sum_range_succ' (rowMass xs) (d+1)]
  simp only [row_zero, row_succ, sum_add_distrib, ← mul_sum]
  exact add_right_comm _ _ _

/-- Evaluate the counting polynomial at 1/4 with denominators cleared. -/
def scaledMass : Rates → ℕ
  | [] => 1
  | (a,b) :: xs => (4+(a+b))*scaledMass xs

theorem prefix_bound (xs : Rates) (d : ℕ) :
    4^xs.length * prefixMass xs d ≤ 4^d * scaledMass xs := by
  induction xs generalizing d with
  | nil =>
    have empty : prefixMass [] d = 1 := by
      unfold prefixMass
      rw [sum_range_succ', row_zero]
      simp [rowMass, table]
    simp only [empty, List.length_nil, pow_zero, scaledMass, mul_one]
    exact Nat.one_le_pow _ _ (by decide)
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [scaledMass, List.length_cons, pow_succ]
    cases d with
    | zero =>
      have p0 (ys : Rates) : prefixMass ys 0 = 1 := by simp [prefixMass, row_zero]
      have prev := ih 0
      rw [p0, pow_zero, mul_one, one_mul] at prev
      rw [p0, pow_zero, mul_one, one_mul, mul_comm]
      exact Nat.mul_le_mul (by omega) prev
    | succ d =>
      rw [prefix_step]
      calc
        _ = 4 * (4^xs.length * prefixMass xs (d+1)) +
            (a+b)*4*(4^xs.length * prefixMass xs d) := by ring
        _ ≤ 4 * (4^(d+1)*scaledMass xs) + (a+b)*4*(4^d*scaledMass xs) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (ih (d+1))) (Nat.mul_le_mul_left _ (ih d))
        _ = _ := by ring

#print axioms prefix_step
#print axioms prefix_bound

private theorem scaled_append (xs ys : Rates) :
    scaledMass (xs ++ ys) = scaledMass xs * scaledMass ys := by
  induction xs with
  | nil => simp [scaledMass]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    simp only [List.cons_append, scaledMass, ih, mul_assoc]

private theorem scaled_plain (n a b : ℕ) (h : a+b ≤ 4) :
    scaledMass (List.replicate n (a,b)) ≤ 8^n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [List.replicate_succ, scaledMass, pow_succ']
    exact Nat.mul_le_mul (by omega) ih

private theorem extra_count (n t : ℕ) (mid top : ℕ × ℕ) (ht : t ≤ 3) :
    (extras n t mid top).length + plainCount n t = n := by
  unfold extras plainCount
  split_ifs <;> simp only [List.length_nil, List.length_cons] <;> omega

theorem profile_scaled (N y z ty tz : ℕ) (hty : ty ≤ 3) (htz : tz ≤ 3)
    (size : y+z ≤ N) :
    scaledMass (profileRates N y z ty tz) ≤ 6 * 8^N := by
  have yellow : 2 * scaledMass (extras y ty (0,4) (8,8)) ≤
      5 * 8^(extras y ty (0,4) (8,8)).length := by
    unfold extras
    split_ifs <;> decide
  have blue : 5 * scaledMass (extras z tz (4,2) (8,2)) ≤
      12 * 8^(extras z tz (4,2) (8,2)).length := by
    unfold extras
    split_ifs <;> decide
  have len : (extras z tz (4,2) (8,2)).length +
      ((extras y ty (0,4) (8,8)).length + (N-y-z + (plainCount z tz + plainCount y ty))) = N := by
    have hy := extra_count y ty (0,4) (8,8) hty
    have hz := extra_count z tz (4,2) (8,2) htz
    omega
  simp only [profileRates, scaled_append]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (10:ℕ))
  refine le_trans (le_of_eq ?_) (le_trans (Nat.mul_le_mul blue (Nat.mul_le_mul yellow
    (Nat.mul_le_mul (scaled_plain (N-y-z) 1 1 (by decide))
      (Nat.mul_le_mul (scaled_plain (plainCount z tz) 2 2 (by decide))
        (scaled_plain (plainCount y ty) 0 2 (by decide)))))) ?_)
  · ring
  have hp := congrArg (fun i => (8:ℕ)^i) len
  simp only [pow_add] at hp
  rw [← hp]
  exact le_of_eq (by ring)

theorem profile_length (N y z ty tz : ℕ) (hty : ty ≤ 3) (htz : tz ≤ 3)
    (size : y+z ≤ N) : (profileRates N y z ty tz).length = N := by
  have hy := extra_count y ty (0,4) (8,8) hty
  have hz := extra_count z tz (4,2) (8,2) htz
  simp only [profileRates, List.length_append, List.length_replicate]
  omega

theorem profile_prefix (N y z ty tz : ℕ) (hty : ty ≤ 3) (htz : tz ≤ 3)
    (size : y+z ≤ N) (small : N ≤ 16) :
    prefixMass (profileRates N y z ty tz) 8 ≤ 6 * 2^32 := by
  have h := prefix_bound (profileRates N y z ty tz) 8
  rw [profile_length N y z ty tz hty htz size] at h
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (4:ℕ)^N)
  refine h.trans ((Nat.mul_le_mul_left _ (profile_scaled N y z ty tz hty htz size)).trans ?_)
  have fac : (8:ℕ)^N = 4^N * 2^N := by rw [← mul_pow, show (4:ℕ)*2 = 8 by decide]
  rw [fac]
  have two := Nat.pow_le_pow_right (by decide : 0 < 2) small
  calc
    _ = 4^N * (4^8 * 6 * 2^N) := by ring
    _ ≤ 4^N * (4^8 * 6 * 2^16) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ two)
    _ = _ := by norm_num

#print axioms profile_prefix

theorem lanes_prefix (xs : Rates) : (∑ i ∈ range 81, lanes xs i) = prefixMass xs 8 := by
  rw [show (81:ℕ) = 9*9 from rfl, flatten9, prefixMass]
  refine sum_congr rfl fun n hn => ?_
  have hn' := mem_range.mp hn
  have cell (e : ℕ) (he : e < 9) :
      lanes xs (9*n+e) = if e ≤ n then table xs n e else 0 := by
    simp only [lanes, show 9*n+e < 81 by omega, true_and,
      show (9*n+e)/9 = n by omega, show (9*n+e)%9 = e by omega]
  symm
  calc
    rowMass xs n = ∑ e ∈ range (n+1), lanes xs (9*n+e) := by
      unfold rowMass
      refine sum_congr rfl fun e he => ?_
      have h := mem_range.mp he
      change table xs n e = lanes xs (9*n+e)
      rw [cell e (by omega), if_pos (by omega)]
    _ = ∑ e ∈ range 9, lanes xs (9*n+e) := by
      refine sum_subset (range_mono (by omega : n+1 ≤ 9)) ?_
      intro e he outside
      have h : ¬ e < n+1 := fun lt => outside (mem_range.mpr lt)
      change lanes xs (9*n+e) = 0
      rw [cell e (mem_range.mp he), if_neg (by omega)]

private theorem prefix_le_mass (xs : Rates) (d : ℕ) : prefixMass xs d ≤ mass xs := by
  induction xs generalizing d with
  | nil =>
    unfold prefixMass
    rw [sum_range_succ', row_zero]
    simp [rowMass, table, mass]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    have step : mass ((a,b)::xs) = mass xs + (a+b)*mass xs := by rw [mass]; ring
    rw [step]
    cases d with
    | zero =>
      have p0 (ys : Rates) : prefixMass ys 0 = 1 := by simp [prefixMass, row_zero]
      have h := ih 0
      rw [p0] at h
      rw [p0]
      exact h.trans (Nat.le_add_right _ _)
    | succ d =>
      rw [prefix_step]
      exact Nat.add_le_add (ih (d+1)) (Nat.mul_le_mul_left _ (ih d))

theorem band_le_two (M A : ℕ) (xs : ℕ → Rates) (ha : ∀ m < M, mass (xs m) ≤ A)
    (r : ℕ) : arrivalBand (runDigits M (fun i => lanes (xs i))) r ≤ A+A :=
  band_le_two_sum M A xs (fun m hm => (lanes_prefix (xs m)).le.trans
    ((prefix_le_mass (xs m) 8).trans (ha m hm))) r

theorem guard_of_mass (M A C : ℕ) (xs : ℕ → Rates) (c : ℕ → ℕ)
    (hc : ∀ i, 81 ≤ i → c i = 0) (bound : ∀ i < 81, c i ≤ C)
    (ha : ∀ m < M, mass (xs m) ≤ A) (budget : C * (A+A) < 2^351) (r : ℕ) :
    conv c (runDigits M (fun i => lanes (xs i))) r < 2^351 := by
  exact conv_lt_guard c _ C 351 hc bound
    (fun j => (Nat.mul_le_mul_left C (band_le_two M A xs ha j)).trans_lt budget) r

#print axioms guard_of_mass

theorem profile_guard (M : ℕ) (xs : ℕ → Rates) (c : ℕ → ℕ)
    (hc : ∀ i, 81 ≤ i → c i = 0) (bound : ∀ i < 81, c i ≤ 999*6*2^300)
    (ha : ∀ m < M, prefixMass (xs m) 8 ≤ 6*2^32) (r : ℕ) :
    conv c (runDigits M (fun i => lanes (xs i))) r < 2^351 := by
  have sumBound : ∀ m < M, (∑ i ∈ range 81, lanes (xs m) i) ≤ 6*2^32 := by
    intro m hm
    rw [lanes_prefix]
    exact ha m hm
  have budget : (999*6*2^300:ℕ) * (6*2^32+6*2^32) < 2^351 := by decide
  exact conv_lt_guard c _ (999*6*2^300) 351 hc bound
    (fun j => (Nat.mul_le_mul_left _ (band_le_two_sum M _ xs sumBound j)).trans_lt budget) r

#print axioms lanes_prefix
#print axioms profile_guard

/-- Equality of packed profiles at arbitrary bases determines the cropped
mass. Choose a common base larger than both full coefficient sums. -/
theorem prefix_of_packed {xs ys : Rates} (h : ∀ B, packed B xs = packed B ys) :
    prefixMass xs 8 = prefixMass ys 8 := by
  let B := mass xs + mass ys + 2
  have pos : 1 < B := by unfold B; omega
  rw [← lanes_prefix, ← lanes_prefix]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have hn : i/9 < 9 := by omega
  have he : i%9 < 9 := by omega
  have hx := packed_digit B pos xs (by unfold B; omega) (i/9) (i%9) hn he
  have hy := packed_digit B pos ys (by unfold B; omega) (i/9) (i%9) hn he
  rw [h B, hy] at hx
  simpa only [lanes, hi', true_and] using hx.symm

theorem grouped_prefix (u : ℕ) (w : Window) (size : w.k+w.x+w.y+w.z ≤ 16)
    (ty : w.ty ≤ 3) (tz : w.tz ≤ 3) (hy : w.y = 0 → w.ty = 0) (hz : w.z = 0 → w.tz = 0) :
    prefixMass (rates (groups w u 6 16)) 8 ≤ 6*2^32 := by
  have eq := prefix_of_packed (fun B => profile_packed B u w ty tz hy hz)
  rw [← eq]
  exact profile_prefix (16-w.k-w.x) w.y w.z w.ty w.tz ty tz (by omega) (by omega)

open Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty (erased eraseThree)

theorem shifted_incoming (M m u : ℕ) (hm : m < M) (ws : ℕ → Window) (c : ℕ → ℕ)
    (hc : ∀ i, 81 ≤ i → c i = 0) (bound : ∀ i < 81, c i ≤ 999*6*2^300)
    (size : ∀ i < M, (ws i).k+(ws i).x+(ws i).y+(ws i).z ≤ 16)
    (ty : ∀ i < M, (ws i).ty ≤ 3) (tz : ∀ i < M, (ws i).tz ≤ 3)
    (hy : ∀ i < M, (ws i).y = 0 → (ws i).ty = 0)
    (hz : ∀ i < M, (ws i).z = 0 → (ws i).tz = 0) :
    let a := runDigits M (fun i => lanes (rates (groups (ws i) u 6 16)))
    ((encode (2^352) 81 c * encode (2^352) (81*M) a) >>> (352*80)) /
      (2^(81*352))^m % 2^351 =
      ∑ n ∈ range 9, ∑ e ∈ range (n+1),
        c (80-(9*n+e)) * incomingWord u 6 16 (ws m) (e+17*(n-e)) := by
  let xs := fun i => rates (groups (ws i) u 6 16)
  have h := profile_guard M xs c hc bound (fun i hi =>
    grouped_prefix u (ws i) (size i hi) (ty i hi) (tz i hi) (hy i hi) (hz i hi))
  have cap : slotCount (groups (ws m) u 6 16) ≤ 16 := by
    have cy := hy m hm
    have cz := hz m hm
    rw [count_q16 (ws m) u 6 (size m hm) (fun h => by
      simp [erased, eraseThree, cy h])
      (fun h => by
      simp [erased, eraseThree, cz h])]
    omega
  exact (shifted_digit c (runDigits M (fun i => lanes (xs i))) M m hm hc
    (runDigits_zero M (fun i => lanes (xs i))) h).trans
    (conv_incoming M m u 6 hm ws c hc cap)

#print axioms grouped_prefix
#print axioms shifted_incoming

/-- With both arrival types at degree one the digit keeps only the
total arrival count. The two predecessor coefficients coincide. -/
theorem row_expansion (gs : List SlotGroup) (n : ℕ) :
    rowMass (rates gs) n = expansion 0 gs n := by
  induction gs generalizing n with
  | nil =>
    cases n with
    | zero => simp [row_zero, expansion]
    | succ n => simp [rowMass, rates, table, expansion]
  | cons g gs tail =>
    obtain ⟨m,a,b⟩ := g
    induction m generalizing n with
    | zero =>
      simp only [rates, List.replicate_zero, List.nil_append, expansion_zero_head]
      exact tail n
    | succ m ih =>
      have hr : rates (⟨m+1,a,b⟩ :: gs) = (a,b) :: rates (⟨m,a,b⟩ :: gs) := by
        simp only [rates, List.replicate_succ, List.cons_append]
      rw [hr, expansion_succ, transfer]
      cases n with
      | zero =>
        have z := ih 0
        rw [row_zero] at z
        simp [row_zero, ← z]
      | succ n =>
        rw [row_succ, ih (n+1), ih n]
        simp only [Nat.zero_add, Nat.succ_le_succ_iff, Nat.zero_le, if_true,
          Nat.add_sub_cancel, add_mul, add_assoc]

#print axioms row_expansion
/-- With the triangular layout, the selected product field is the
kept sum in row order. The number of rows may be smaller than nine. -/
theorem shifted_triangle (N L width g M m : ℕ) (len : L = N*(N+1)/2) (hL : 0 < L)
    (hg : g < width) (hm : m < M) (c : ℕ → ℕ) (a : ℕ → ℕ → ℕ)
    (hc : ∀ i, L ≤ i → c i = 0) (h : ∀ r, conv c (fieldDigits L M a) r < 2^g) :
    ((encode (2^width) L c * encode (2^width) (L*M) (fieldDigits L M a)) >>>
      (width*(L-1))) / (2^(L*width))^m % 2^g =
        ∑ n ∈ range N, ∑ e ∈ range (n+1),
          c (L-1-(n*(n+1)/2+e)) * a m (n*(n+1)/2+e) := by
  rw [shifted_fields L width g M m hL hg hm c a hc h]
  have eq := Uniform2754.LightTriIndex.tri_sum (fun j => c (L-1-j) * a m j) N
  rw [← len] at eq
  exact eq.symm

#print axioms shifted_triangle

end Uniform2754.LightSlotGrid
