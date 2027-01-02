import Uniform2752FinalPGuardArrivals
import Uniform2752FinalPCstDefs

/-!
# The built guard bank against `cellGuardFee` (item d3 of the `hGV2` chain)

For the bank `buildGuardFeeBank q` that `guardNumWith` reads, every leaf it uses pays the
convolution term:

    cellGuardFee k t (laneTheta q k r) · 2^40 ≤ (buildGuardFeeBank q).get (guardIdx k t r) / 2^204

for `k ≤ min q 8`, `t ≤ 4`, `r ≤ 48` (`bankLeaf`). The pieces:
* `natBuild_get` and `bank_leaf`: the bank holds `computeGuardFee q k t r` at `guardIdx k t r`.
  Those leaves sit below `(min q 8 + 1) · 245`, so the zero leaves beyond `min q 8` are never
  read.
* `ceilDiv_ge`: the 244-bit ceiling is an upper bound.
* `laneTheta_eq`: `laneTheta q k r = k · guardBase1Num · 2^r / (q · guardBase1Den)`, by a kernel
  check of the constant (`const_eq`).
* `fee_frac`, `fs_eq`, `f1_eq`: the two integer branches of `computeGuardFee` are
  `Moment.fee θ x` times the common denominator, exactly.
* `hist10_list`, `hist20_list`, `hist11_list`: the `FastPairs` histogram counts are the
  `guardHist` lists (kernel checks). `histMean10/20/11`: their means are `guardMean`.
* `firstCell_table`: `firstCell k t = guardMean k t` for `k ≤ 8`, `t ≤ 4`, including the
  default 1 when `k ≥ 4` or `t = 4`.
* `run_mono` and `run_mul`: `Saturate.run` is monotone in `f` on lists in `[0, 1]`, and linear.
* `guardRun`: so `2^40 · run (cellGuardFee s.k · θ) ≤ guardNumWith / guardDen`.

The only margin per leaf is the ceiling. Hypotheses, satisfiable together: `k ≤ min q 8`,
`t ≤ 4`, `r ≤ 48` (for instance `q = 1`, `k = 1`, `t = 0`, `r = 1`), and for `guardRun`
`s.w ≤ n`, the generator's state invariant.
-/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.CellCommon
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

/-! ### The bank -/

theorem natBuild_get (f : ℕ → ℕ) :
    ∀ (d base stride idx : ℕ), idx < 2 ^ d →
      (NatBank.build f d base stride).get idx = f (base + idx * stride)
  | 0, base, stride, idx, h => by
      have h0 : idx = 0 := by omega
      subst h0
      simp [NatBank.build, NatBank.get]
  | d + 1, base, stride, idx, h => by
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      have hdiv : idx / 2 < 2 ^ d := by omega
      simp only [NatBank.build, NatBank.get]
      by_cases he : idx % 2 = 0
      · rw [if_pos he, natBuild_get f d base (2 * stride) (idx / 2) hdiv]
        have hid : 2 * (idx / 2) = idx := by omega
        congr 1
        calc base + (idx / 2) * (2 * stride) = base + (2 * (idx / 2)) * stride := by ring
          _ = base + idx * stride := by rw [hid]
      · rw [if_neg he, natBuild_get f d (base + stride) (2 * stride) (idx / 2) hdiv]
        have hid : 2 * (idx / 2) + 1 = idx := by omega
        congr 1
        calc (base + stride) + (idx / 2) * (2 * stride) = base + (2 * (idx / 2) + 1) * stride := by
              ring
          _ = base + idx * stride := by rw [hid]

theorem bank_leaf (q k t r : ℕ) (hk : k ≤ min q 8) (ht : t ≤ 4) (hr : r ≤ 48) :
    (buildGuardFeeBank q).get (guardIdx k t r) = computeGuardFee q k t r := by
  have hk8 : k ≤ 8 := hk.trans (min_le_right _ _)
  unfold buildGuardFeeBank
  rw [natBuild_get _ 12 0 1 _ (by unfold guardIdx; omega)]
  simp only [zero_add, mul_one]
  unfold guardFeeLeaf guardIdx
  rw [if_neg (by omega)]
  have e1 : ((k*5+t)*49+r) % 49 = r := by omega
  have e2 : ((k*5+t)*49+r) / 49 = k*5+t := by omega
  have e3 : (k*5+t)/5 = k := by omega
  have e4 : (k*5+t)%5 = t := by omega
  simp only [e1, e2, e3, e4]

theorem ceilDiv_ge (a b : ℕ) (hb : 0 < b) : (a : ℚ) / b ≤ ceilDiv a b := by
  unfold ceilDiv
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  have key : a ≤ b * ((a + b - 1) / b) := by
    generalize b * ((a + b - 1) / b) = Y at h1 ⊢
    generalize (a + b - 1) % b = Z at h1 h2
    omega
  rw [div_le_iff₀ (by exact_mod_cast hb), mul_comm]
  exact_mod_cast key

/-! ### The threshold -/

theorem const_eq : (Moment.width / Load.unitCap 0) * (16 : ℚ) * (2 : ℚ) ^ 44 / (2:ℚ)^16 =
    (guardBase1Num : ℚ) / guardBase1Den := by
  decide +kernel

theorem base_pos : 0 < guardBase1Num ∧ 0 < guardBase1Den := by decide

theorem laneTheta_eq (q k r : ℕ) (hq : 0 < q) :
    laneTheta q k r = if r = 0 ∨ k = 0 then (0:ℚ) else
      ((k * guardBase1Num * (1 <<< r) : ℕ) : ℚ) / ((q * guardBase1Den : ℕ) : ℚ) := by
  unfold laneTheta
  split_ifs with h
  · rfl
  · have c := const_eq
    have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
    have hD : (guardBase1Den : ℚ) ≠ 0 := by exact_mod_cast base_pos.2.ne'
    rw [Nat.shiftLeft_eq, one_mul]
    push_cast
    have e : Moment.width / Load.unitCap 0 * 16 * 2 ^ 44 * (k / q) * 2 ^ r / 2 ^ 16 =
        (Moment.width / Load.unitCap 0 * 16 * 2 ^ 44 / 2 ^ 16) * k * 2 ^ r / q := by
      field_simp
    rw [e, c]
    field_simp

/-! ### The fee in integer form -/

theorem fee_frac (N D x : ℚ) (hN : 0 < N) (hD : 0 < D) :
    Moment.fee (N/D) x =
      if x*D ≤ 2*N then x^2*D^2/(4*N*D) else (x*D - N)*4*N/(4*N*D) := by
  have h2 : x ≤ 2*(N/D) ↔ x*D ≤ 2*N := by rw [mul_div_assoc', le_div_iff₀ hD]
  unfold Moment.fee Moment.cut
  by_cases h : x*D ≤ 2*N
  · rw [if_pos h, min_eq_left (h2.mpr h)]
    field_simp
    try ring
  · rw [if_neg h, min_eq_right (le_of_lt (not_le.mp (mt h2.mp h)))]
    field_simp
    try ring

def fsNat (thN thD x : ℕ) : ℕ :=
  if x * thD ≤ 2 * thN * 1020 then x * x * thD * thD else (x * thD - thN * 1020) * 4 * thN * 1020

theorem fs_eq (thN thD x : ℕ) (hN : 0 < thN) (hD : 0 < thD) :
    (fsNat thN thD x : ℚ) = Moment.fee ((thN:ℚ)/thD) ((x:ℚ)/1020) * (1040400*4*thN*thD) := by
  have hN' : (0:ℚ) < thN := by exact_mod_cast hN
  have hD' : (0:ℚ) < thD := by exact_mod_cast hD
  rw [fee_frac _ _ _ hN' hD']
  have hc : ((x:ℚ)/1020*thD ≤ 2*thN) ↔ x * thD ≤ 2 * thN * 1020 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    exact_mod_cast Iff.rfl
  unfold fsNat
  by_cases h : x * thD ≤ 2 * thN * 1020
  · rw [if_pos h, if_pos (hc.mpr h)]
    push_cast
    field_simp
    ring
  · rw [if_neg h, if_neg (mt hc.mp h)]
    have hle : thN * 1020 ≤ x * thD := by omega
    push_cast [Nat.cast_sub hle]
    field_simp
    ring

theorem f1_eq (thN thD : ℕ) (hN : 0 < thN) (hD : 0 < thD) :
    ((if thD ≤ 2 * thN then thD * thD else (thD - thN) * 4 * thN : ℕ) : ℚ) =
      Moment.fee ((thN:ℚ)/thD) 1 * (4*thN*thD) := by
  have hN' : (0:ℚ) < thN := by exact_mod_cast hN
  have hD' : (0:ℚ) < thD := by exact_mod_cast hD
  rw [fee_frac _ _ _ hN' hD']
  have hc : ((1:ℚ)*thD ≤ 2*thN) ↔ thD ≤ 2 * thN := by
    rw [one_mul]; exact_mod_cast Iff.rfl
  by_cases h : thD ≤ 2 * thN
  · rw [if_pos h, if_pos (hc.mpr h)]
    push_cast
    field_simp
    try ring
  · rw [if_neg h, if_neg (mt hc.mp h)]
    have hle : thN ≤ thD := by omega
    push_cast [Nat.cast_sub hle]
    field_simp
    try ring

/-! ### Tables -/

def histList (k t : ℕ) : List (ℕ × ℕ) := ((guardHist k t).map Prod.snd).getD []
def cnt (L : List (ℕ × ℕ)) (x : ℕ) : ℕ := (L.map fun p => if p.1 = x then p.2 else 0).sum

theorem hist10_list : ∀ x < 5, FastPairs.hist10Count x = cnt (histList 1 0) x := by decide +kernel
theorem hist20_list : ∀ x < 314, FastPairs.hist20Count x = cnt (histList 2 0) x := by
  decide +kernel
theorem hist11_list : ∀ x < 314, FastPairs.hist11Count x = cnt (histList 1 1) x := by
  decide +kernel
theorem keys10 : ∀ p ∈ histList 1 0, p.1 < 5 := by decide +kernel
theorem keys20 : ∀ p ∈ histList 2 0, p.1 < 314 := by decide +kernel
theorem keys11 : ∀ p ∈ histList 1 1, p.1 < 314 := by decide +kernel

theorem histMean10 : ((histList 1 0).map fun p => p.2 * p.1).sum * (guardMean 1 0).2 =
    (guardMean 1 0).1 * 1020 * 1020 := by decide +kernel
theorem histMean20 : ((histList 2 0).map fun p => p.2 * p.1).sum * (guardMean 2 0).2 =
    (guardMean 2 0).1 * 1020 * 1040400 := by decide +kernel
theorem histMean11 : ((histList 1 1).map fun p => p.2 * p.1).sum * (guardMean 1 1).2 =
    (guardMean 1 1).1 * 1020 * 6242400 := by decide +kernel

theorem guard10 : guardHist 1 0 = some (1020, histList 1 0) := rfl
theorem guard20 : guardHist 2 0 = some (1040400, histList 2 0) := rfl
theorem guard11 : guardHist 1 1 = some (6242400, histList 1 1) := rfl

theorem guardNone (k t : ℕ) (h : ¬ ((k = 1 ∧ t = 0) ∨ (k = 2 ∧ t = 0) ∨ (k = 1 ∧ t = 1))) :
    guardHist k t = none := by
  unfold guardHist
  split <;> simp_all

theorem meanPos (k t : ℕ) : 0 < (guardMean k t).2 := by
  unfold guardMean
  split <;> norm_num

theorem firstCell_table (k t : ℕ) (hk : k ≤ 8) (ht : t ≤ 4) :
    PhysicalRanks.firstCell k t = ((guardMean k t).1 : ℚ) / (guardMean k t).2 := by
  interval_cases k <;> interval_cases t <;>
    norm_num [PhysicalRanks.firstCell, guardMean, PhysicalRanks.firstCond00,
      PhysicalRanks.firstCond01, PhysicalRanks.firstCond02, PhysicalRanks.firstCond03,
      PhysicalRanks.firstCond10, PhysicalRanks.firstCond11, PhysicalRanks.firstCond12,
      PhysicalRanks.firstCond13, PhysicalRanks.firstCond20, PhysicalRanks.firstCond21,
      PhysicalRanks.firstCond22, PhysicalRanks.firstCond23, PhysicalRanks.firstCond30,
      PhysicalRanks.firstCond31, PhysicalRanks.firstCond32, PhysicalRanks.firstCond33]

/-! ### Sums over a histogram list -/

theorem sum_cnt (L : List (ℕ × ℕ)) (N : ℕ) (hL : ∀ p ∈ L, p.1 < N) (φ : ℕ → ℚ) :
    ∑ x ∈ range N, (cnt L x : ℚ) * φ x = (L.map fun p => (p.2 : ℚ) * φ p.1).sum := by
  induction L with
  | nil => simp [cnt]
  | cons p L ih =>
    have hp : p.1 < N := hL p (by simp)
    have hL' : ∀ q ∈ L, q.1 < N := fun q hq => hL q (by simp [hq])
    have e (x : ℕ) : (cnt (p :: L) x : ℚ) = (if p.1 = x then (p.2:ℚ) else 0) + cnt L x := by
      unfold cnt
      simp only [List.map_cons, List.sum_cons]
      push_cast
      split_ifs <;> simp
    simp only [e, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq, mem_range,
      if_pos hp, ih hL', List.map_cons, List.sum_cons]

theorem foldl_sum (g : ℕ × ℕ → ℕ) (L : List (ℕ × ℕ)) (a : ℕ) :
    L.foldl (fun s xc => s + g xc) a = a + (L.map g).sum := by
  induction L generalizing a with
  | nil => simp
  | cons p L ih => simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring

theorem list_cast (L : List (ℕ × ℕ)) (g : ℕ × ℕ → ℕ) :
    (((L.map g).sum : ℕ) : ℚ) = (L.map fun p => (g p : ℚ)).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp [ih]

/-! ### One leaf -/

theorem castSum (L : List (ℕ × ℕ)) (g : ℕ × ℕ → ℕ) (G : ℕ × ℕ → ℚ) (c : ℚ)
    (h : ∀ p, (g p : ℚ) = G p * c) : (((L.map g).sum : ℕ) : ℚ) = (L.map G).sum * c := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih, h p]
    ring

/-- The histogram value of a cell as a list sum. -/
theorem histValue (L : List (ℕ × ℕ)) (N : ℕ) (tot : ℚ) (hL : ∀ p ∈ L, p.1 < N)
    (count : ℕ → ℕ) (hcount : ∀ x < N, count x = cnt L x) (φ : ℚ → ℚ) :
    (∑ x ∈ range N, (count x : ℚ) * φ ((x : ℚ)/1020)) / tot =
      (L.map fun p => (p.2 : ℚ) * φ ((p.1 : ℚ)/1020)).sum / tot := by
  rw [← sum_cnt L N hL (fun x => φ ((x : ℚ)/1020))]
  congr 1
  refine sum_congr rfl fun x hx => ?_
  rw [hcount x (mem_range.mp hx)]

theorem thetaPos (q k r : ℕ) (hk : k ≠ 0) (hq : 0 < q) :
    0 < k * guardBase1Num * (1 <<< r) ∧ 0 < q * guardBase1Den := by
  rw [Nat.shiftLeft_eq, one_mul]
  exact ⟨Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hk) base_pos.1) (Nat.two_pow_pos r),
    Nat.mul_pos hq base_pos.2⟩

theorem histLeaf (q k t r tot : ℕ) (L : List (ℕ × ℕ)) (hg : guardHist k t = some (tot, L))
    (hr : r ≠ 0) (hk : k ≠ 0) (hq : 0 < q) (htot : 0 < tot) (val : ℚ)
    (hval : val = (L.map fun p => (p.2 : ℚ) *
      Moment.fee (laneTheta q k r) ((p.1 : ℚ)/1020)).sum / (tot : ℚ)) :
    val * 2^40 ≤ (computeGuardFee q k t r : ℚ) / 2^204 := by
  have hθ := laneTheta_eq q k r hq
  rw [if_neg (by tauto)] at hθ
  obtain ⟨hN, hD⟩ := thetaPos q k r hk hq
  unfold computeGuardFee
  rw [if_neg (by tauto)]
  simp only [hg]
  generalize k * guardBase1Num * (1 <<< r) = thN at hθ hN ⊢
  generalize q * guardBase1Den = thD at hθ hD ⊢
  show val * 2^40 ≤ (ceilDiv ((L.foldl (fun s xc => s + xc.2 * fsNat thN thD xc.1) 0) <<< 244)
    (tot * 4 * thN * thD * 1040400) : ℚ) / 2^204
  rw [foldl_sum, zero_add]
  have hN' : (0:ℚ) < thN := by exact_mod_cast hN
  have hD' : (0:ℚ) < thD := by exact_mod_cast hD
  have hA := castSum L (fun xc => xc.2 * fsNat thN thD xc.1)
    (fun p => (p.2 : ℚ) * Moment.fee ((thN:ℚ)/thD) ((p.1 : ℚ)/1020)) (1040400*4*thN*thD)
    (fun p => by push_cast; rw [fs_eq thN thD p.1 hN hD]; ring)
  generalize (L.map fun xc => xc.2 * fsNat thN thD xc.1).sum = A at hA ⊢
  have hden : 0 < tot * 4 * thN * thD * 1040400 := by positivity
  have hc := ceilDiv_ge (A <<< 244) (tot * 4 * thN * thD * 1040400) hden
  refine le_trans ?_ (div_le_div_of_nonneg_right hc (by positivity))
  rw [Nat.shiftLeft_eq, Nat.cast_mul, hA, hval, hθ]
  have ht' : (0:ℚ) < tot := by exact_mod_cast htot
  push_cast
  apply le_of_eq
  field_simp
  ring

/-- The mean-branch leaf: `firstCell · fee θ 1`. -/
theorem meanLeaf (q k t r : ℕ) (hg : guardHist k t = none) (hr : r ≠ 0) (hk : k ≠ 0)
    (hq : 0 < q) :
    ((guardMean k t).1 : ℚ) / (guardMean k t).2 * Moment.fee (laneTheta q k r) 1 * 2^40 ≤
      (computeGuardFee q k t r : ℚ) / 2^204 := by
  have hθ := laneTheta_eq q k r hq
  rw [if_neg (by tauto)] at hθ
  obtain ⟨hN, hD⟩ := thetaPos q k r hk hq
  have hm := meanPos k t
  rw [hθ]
  unfold computeGuardFee
  rw [if_neg (by tauto)]
  simp only [hg]
  generalize k * guardBase1Num * (1 <<< r) = thN at hN ⊢
  generalize q * guardBase1Den = thD at hD ⊢
  have f1 := f1_eq thN thD hN hD
  generalize (if thD ≤ 2 * thN then thD * thD else (thD - thN) * 4 * thN) = F at f1 ⊢
  generalize guardMean k t = m at hm ⊢
  have hden : 0 < m.2 * 4 * thN * thD := by positivity
  have hc := ceilDiv_ge ((m.1 * F) <<< 244) (m.2 * 4 * thN * thD) hden
  refine le_trans ?_ (div_le_div_of_nonneg_right hc (by positivity))
  have hN' : (0:ℚ) < thN := by exact_mod_cast hN
  have hD' : (0:ℚ) < thD := by exact_mod_cast hD
  have hm' : (0:ℚ) < m.2 := by exact_mod_cast hm
  rw [Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_mul, f1]
  push_cast
  apply le_of_eq
  field_simp
  ring

/-- The zero-threshold leaf (`r = 0` or `k = 0`): the plain first moment. -/
theorem zeroLeaf (q k t r : ℕ) (h : r = 0 ∨ k = 0) :
    ((guardMean k t).1 : ℚ) / (guardMean k t).2 * 2^40 ≤ (computeGuardFee q k t r : ℚ) / 2^204 := by
  have hm := meanPos k t
  unfold computeGuardFee
  rw [if_pos h]
  generalize guardMean k t = m at hm ⊢
  have hc := ceilDiv_ge (m.1 <<< 244) m.2 hm
  refine le_trans ?_ (div_le_div_of_nonneg_right hc (by positivity))
  have hm' : (0:ℚ) < m.2 := by exact_mod_cast hm
  rw [Nat.shiftLeft_eq]
  push_cast
  apply le_of_eq
  field_simp
  ring

/-! ### Every leaf -/

theorem list_div (L : List (ℕ × ℕ)) :
    (L.map fun p => (p.2 : ℚ) * ((p.1 : ℚ)/1020)).sum =
      (((L.map fun p => p.2 * p.1).sum : ℕ) : ℚ) / 1020 := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    push_cast
    ring

theorem histMean_val (L : List (ℕ × ℕ)) (tot m1 m2 : ℕ) (hm2 : 0 < m2) (htot : 0 < tot)
    (h : (L.map fun p => p.2 * p.1).sum * m2 = m1 * 1020 * tot) :
    (L.map fun p => (p.2 : ℚ) * ((p.1 : ℚ)/1020)).sum / tot = (m1 : ℚ) / m2 := by
  rw [list_div]
  have h' : (((L.map fun p => p.2 * p.1).sum : ℕ) : ℚ) * m2 = m1 * 1020 * tot := by
    exact_mod_cast h
  have : (0:ℚ) < m2 := by exact_mod_cast hm2
  have : (0:ℚ) < tot := by exact_mod_cast htot
  field_simp
  linarith

theorem feeZeroList (L : List (ℕ × ℕ)) :
    (L.map fun p => (p.2 : ℚ) * Moment.fee 0 ((p.1 : ℚ)/1020)).sum =
      (L.map fun p => (p.2 : ℚ) * ((p.1 : ℚ)/1020)).sum := by
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [Moment.feeZero _ (by positivity)]

/-- Every leaf that `guardNumWith` reads pays its convolution term. -/
theorem bankLeaf (q k t r : ℕ) (hk : k ≤ min q 8) (ht : t ≤ 4) (hr : r ≤ 48) :
    PhysicalRanks.cellGuardFee k t (laneTheta q k r) * 2^40 ≤
      ((buildGuardFeeBank q).get (guardIdx k t r) : ℚ) / 2^204 := by
  have hk8 : k ≤ 8 := hk.trans (min_le_right _ _)
  rw [bank_leaf q k t r hk ht hr]
  by_cases hz : r = 0 ∨ k = 0
  · have h0 : laneTheta q k r = 0 := by unfold laneTheta; rw [if_pos hz]
    rw [h0]
    refine le_trans (le_of_eq ?_) (zeroLeaf q k t r hz)
    unfold PhysicalRanks.cellGuardFee
    split_ifs with h1 h2 h3
    · obtain ⟨rfl, rfl⟩ := h1
      have m := histMean_val _ 1020 _ _ (meanPos 1 0) (by norm_num) histMean10
      rw [Nat.cast_ofNat] at m
      rw [histValue (histList 1 0) 5 1020 keys10 _ hist10_list, feeZeroList, m]
    · obtain ⟨rfl, rfl⟩ := h2
      have m := histMean_val _ 1040400 _ _ (meanPos 2 0) (by norm_num) histMean20
      rw [Nat.cast_ofNat] at m
      rw [histValue (histList 2 0) 314 1040400 keys20 _ hist20_list, feeZeroList, m]
    · obtain ⟨rfl, rfl⟩ := h3
      have m := histMean_val _ 6242400 _ _ (meanPos 1 1) (by norm_num) histMean11
      rw [Nat.cast_ofNat] at m
      rw [histValue (histList 1 1) 314 6242400 keys11 _ hist11_list, feeZeroList, m]
    · rw [firstCell_table k t hk8 ht, Moment.feeZero 1 (by norm_num), mul_one]
  · have hq : 0 < q := by
      have : k ≠ 0 := fun e => hz (Or.inr e)
      have : k ≤ q := hk.trans (min_le_left _ _)
      omega
    have hr0 : r ≠ 0 := fun e => hz (Or.inl e)
    have hk0 : k ≠ 0 := fun e => hz (Or.inr e)
    unfold PhysicalRanks.cellGuardFee
    split_ifs with h1 h2 h3
    · obtain ⟨rfl, rfl⟩ := h1
      exact histLeaf q 1 0 r 1020 (histList 1 0) guard10 hr0 hk0 hq (by norm_num) _
        (by rw [histValue (histList 1 0) 5 1020 keys10 _ hist10_list, Nat.cast_ofNat])
    · obtain ⟨rfl, rfl⟩ := h2
      exact histLeaf q 2 0 r 1040400 (histList 2 0) guard20 hr0 hk0 hq (by norm_num) _
        (by rw [histValue (histList 2 0) 314 1040400 keys20 _ hist20_list, Nat.cast_ofNat])
    · obtain ⟨rfl, rfl⟩ := h3
      exact histLeaf q 1 1 r 6242400 (histList 1 1) guard11 hr0 hk0 hq (by norm_num) _
        (by rw [histValue (histList 1 1) 314 6242400 keys11 _ hist11_list, Nat.cast_ofNat])
    · rw [firstCell_table k t hk8 ht]
      exact meanLeaf q k t r (guardNone k t (by tauto)) hr0 hk0 hq

/-! ### Through `Saturate.run` -/

theorem run_mono (f g : ℕ → ℚ) (hfg : ∀ t ≤ 4, f t ≤ g t) (l : List ℚ)
    (hl : ∀ a ∈ l, 0 ≤ a ∧ a ≤ 1) (i : ℕ) :
    Saturate.run f l i ≤ Saturate.run g l i := by
  induction l generalizing i with
  | nil => exact hfg _ (min_le_left _ _)
  | cons a l ih =>
    have ha := hl a (by simp)
    have hl' : ∀ b ∈ l, 0 ≤ b ∧ b ≤ 1 := fun b hb => hl b (by simp [hb])
    simp only [Saturate.run]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih hl' i) (by linarith))
      (mul_le_mul_of_nonneg_left (ih hl' _) ha.1)

theorem run_mul (c : ℚ) (f : ℕ → ℚ) (l : List ℚ) (i : ℕ) :
    Saturate.run (fun t => c * f t) l i = c * Saturate.run f l i := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => simp only [Saturate.run, ih]; ring

theorem probs_unit (ps : List ℕ) (h : ∀ p ∈ ps, p ≤ 79872) :
    ∀ a ∈ PhysicalRanks.probs ps, 0 ≤ a ∧ a ≤ 1 := by
  intro a ha
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  have := h p hp
  constructor
  · positivity
  · rw [div_le_one (by norm_num)]
    exact_mod_cast this

/-- The leaf bound passes through `guardNumRun`. -/
theorem guardRun (q : ℕ) (s : Uniform2754.ChainCompact.Mix.State) (r : ℕ)
    (hk : s.k ≤ min q 8) (hr : r ≤ 48) (hw : s.w ≤ q - s.k - s.x - s.y - s.h) :
    2^40 * Saturate.run (fun t => PhysicalRanks.cellGuardFee s.k t (laneTheta q s.k r))
        (PhysicalRanks.probs (PhysicalRanks.rates s.h s.w (q - s.k - s.x - s.y - s.h - s.w))) 0 ≤
      (guardNumWith q (buildGuardFeeBank q) s r : ℚ) / guardDen q s := by
  rw [PhysicalRanks.guardNumRun q _ s r hw, ← run_mul]
  refine run_mono _ _ (fun t ht => ?_) _ (probs_unit _ (PhysicalRanks.rates_le _ _ _)) 0
  rw [mul_comm]
  exact bankLeaf q s.k t r hk ht hr

end
end Uniform2754.ChainDetailed.Product.CellCommon
