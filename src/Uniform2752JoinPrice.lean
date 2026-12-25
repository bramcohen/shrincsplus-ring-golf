import Alias29PortAll
import Alias29PortPairStop
import Uniform2752JoinTails

/-! Cost of an honest alternating join, including the requested prefixes
of its two children. The numerical row below is HT1 at depth 5. -/

namespace Uniform2752.JoinPrice
open ShrincsGolfCandidate.Match
open Finset BigOperators

/-- Denominator for the rounded upper tails. -/
def scale : ℕ := 2^24

/-- At a prefix with p possible pairs, the variance times d² is
(d−1)p and the positive part of the gap times d is p ∸ d(t−1).
Round the one-sided variance bound upwards, including the trivial
bound 1 when the gap vanishes. -/
def weight (d p t : ℕ) : ℕ :=
  if t = 0 then 0 else if p = 0 then scale else
  let v := (d - 1) * p
  (v * scale) ⌈/⌉ (v + (p - d * (t - 1)) ^ 2)

private theorem weight_mono {d : ℕ} (hd : 1 < d) (p : ℕ) :
    Monotone (weight d p) := by
  intro i j hij
  by_cases hi : i = 0
  · simp [weight, hi]
  have hj : j ≠ 0 := by omega
  by_cases hp : p = 0
  · simp [weight, hi, hj, hp]
  have hv := Nat.mul_pos (Nat.sub_pos_of_lt hd) (Nat.pos_of_ne_zero hp)
  simp only [weight, hi, hj, hp, if_false]
  apply (ceilDiv_le_iff_le_mul (Nat.add_pos_left hv _)).mpr
  refine le_trans ((ceilDiv_le_iff_le_mul (Nat.add_pos_left hv ((p-d*(j-1))^2))).mp le_rfl) ?_
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left
    (Nat.pow_le_pow_left (Nat.sub_le_sub_left
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hij _)) _) _) _)

theorem tail {d : ℕ} (hd : 1 < d) (n m t : ℕ) :
    pT (Fin d) n m t ≤ (weight d (n*m) t : ℝ) / scale := by
  have : NeZero d := ⟨by omega⟩
  have hs : (0:ℝ) < scale := by norm_num [scale]
  by_cases ht : t = 0
  · simp [ht, pT, pr, weight]
  have one : pT (Fin d) n m t ≤ 1 := pr_le_one _
  by_cases hp : n*m = 0
  · simpa [weight, ht, hp, hs.ne'] using one
  let v := (d - 1) * (n*m)
  let δ := n*m - d * (t - 1)
  have hv : 0 < v := Nat.mul_pos (Nat.sub_pos_of_lt hd) (Nat.pos_of_ne_zero hp)
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have hr : (v : ℝ) / (v + δ^2) ≤ (weight d (n*m) t : ℝ) / scale := by
    rw [div_le_div_iff₀ (by positivity) hs, mul_comm _ ((v : ℝ) + δ^2)]
    simp only [weight, ht, hp, if_false]
    exact_mod_cast (ceilDiv_le_iff_le_mul (Nat.add_pos_left hv (δ^2))).mp
      (le_refl ((v * scale) ⌈/⌉ (v + δ^2)))
  refine le_trans ?_ hr
  by_cases h : d * (t - 1) < n*m
  · have dp : (0:ℝ) < d := by positivity
    have hg : (δ : ℝ) = n * (m:ℝ) - d * (t - 1 : ℝ) := by
      unfold δ
      rw [Nat.cast_sub h.le, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ t)]
      simp
    have hm : (t:ℝ) - 1 < n * (m:ℝ) / d := by
      have pos : (0:ℝ) < δ := by exact_mod_cast Nat.sub_pos_of_lt h
      rw [lt_div_iff₀ dp, mul_comm]
      linarith
    refine (cantelli (R := Fin d) n m t (n * m / (d:ℝ))
      (n * m / (d:ℝ) * (1 - 1 / d)) (by simp) (by simp) hm).trans_eq ?_
    have he : (v:ℝ) = (d - 1 : ℝ) * (n * (m:ℝ)) := by
      simp [v, Nat.cast_sub hd.le]
    rw [← mul_div_mul_left _ _ (pow_ne_zero 2 dp.ne'), he, hg]
    congr 1 <;> field_simp
    ring
  · have hδ : δ = 0 := Nat.sub_eq_zero_of_le (le_of_not_gt h)
    simpa [hδ, hv'.ne'] using one

/-- Sum of the increases over the cost at zero, weighted by the
probability that the next read is still needed. -/
def score (d : ℕ) (W : ℕ → ℕ) (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => score d W t s + (W (s+1) - W s) * weight d (((s+1)/2) * (s/2)) t

theorem mean {d : ℕ} (hd : 1 < d) (N t : ℕ) {W : ℕ → ℕ} (hW : Monotone W) :
    𝔼 p, ((W (Pair.used (R := Fin d) N t p) - W 0 : ℕ) : ℝ) ≤
      (score d W t N : ℝ) / scale := by
  have : NeZero d := ⟨by omega⟩
  let G (s : ℕ) : ℝ := (W s : ℝ) - W 0
  let q (s : ℕ) := (weight d (((s+1)/2) * (s/2)) t : ℝ) / scale
  have hg : Monotone G := fun _ _ h => sub_le_sub (Nat.cast_le.mpr (hW h)) le_rfl
  have e (k : ℕ) : G 0 + ∑ s ∈ range k, (G (s+1) - G s) * q s =
      (score d W t k : ℝ) / scale := by
    induction k with
    | zero => simp [score, G]
    | succ k ih =>
      rw [sum_range_succ, ← add_assoc, ih, score, Nat.cast_add, Nat.cast_mul,
        Nat.cast_sub (hW (Nat.le_succ k)), add_div, mul_div_assoc]
      simp [G, q]
  simp only [Nat.cast_sub (hW (Nat.zero_le _))]
  exact (Pair.ex_used_le (R := Fin d) N t G q hg (fun _ _ => tail hd _ _ _)).trans_eq (e N)

theorem score_mono {d : ℕ} (hd : 1 < d) (N : ℕ) (W : ℕ → ℕ) :
    Monotone (fun t => score d W t N) := by
  intro i j hij
  induction N with
  | zero => exact le_rfl
  | succ n ih => exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (weight_mono hd _ hij))

/-- Round after allowing for growth of the exponential over the
variable part of the bill. The cost at zero is paid separately. -/
def rounded (N : ℕ) (W : ℕ → ℕ) (q : ℕ) :=
  W 0 + (300000 * q) ⌈/⌉ (scale * (300000 - (W N - W 0)))

theorem rounded_mono (N : ℕ) (W : ℕ → ℕ) : Monotone (rounded N W) := by
  intro i j hij
  simp only [rounded, Nat.ceilDiv_eq_add_pred_div]
  exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.sub_le_sub_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hij) _) _)) _

def price (d N : ℕ) (W : ℕ → ℕ) (t : ℕ) :=
  rounded N W (score d W t N)

theorem price_mono {d : ℕ} (hd : 1 < d) (N : ℕ) (W : ℕ → ℕ) :
    Monotone (price d N W) :=
  (rounded_mono N W).comp (score_mono hd N W)

theorem price_zero (d N : ℕ) (W : ℕ → ℕ) : price d N W 0 = W 0 := by
  have hs (n : ℕ) : score d W 0 n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [score, weight, ih]
  simp [price, rounded, hs]

variable {z : ℝ}

/-- Bound the geometric sum by its largest summand times its length.
This avoids evaluating large powers in each row. -/
private theorem linear (hz : 1 ≤ z) (hu : z ≤ 1 + 1 / 300000)
    {w M : ℕ} (hw : w ≤ M) (hM : M < 300000) :
    z ^ w ≤ 1 + (w:ℝ) * (300000 / (300000 - M : ℝ)) * (z - 1) := by
  have hpos : 0 < (300000 - M : ℝ) := sub_pos.mpr (by exact_mod_cast hM)
  have g : z ^ w - 1 ≤ (w:ℝ) * z ^ w * (z - 1) := by
    rw [← geom_sum_mul]
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hz)
    simpa using (sum_le_sum (s := range w) (fun i hi =>
      pow_le_pow_right₀ hz (mem_range.mp hi).le))
  have hb : z ^ w ≤ 300000 / (300000 - M : ℝ) := by
    have h : (w:ℝ) * z ^ w * (z - 1) ≤ M * z ^ w * (1/300000) := by
      have h0 : 0 ≤ z := by linarith
      have hh : z - 1 ≤ 1/300000 := by linarith
      gcongr
    rw [le_div_iff₀ hpos]
    linarith
  linarith [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg w)) (sub_nonneg.mpr hz)]

/-- Convert a scaled mean bound to an exponential price for any read
count at most N. This step is common to uniform and reduced labels. -/
theorem moment_of_mean {Ω : Type} [Fintype Ω] [Nonempty Ω] {N q : ℕ}
    (hz : 1 ≤ z) (hu : z ≤ 1 + 1 / 300000)
    {W : ℕ → ℕ} (hW : Monotone W) (hM : W N - W 0 < 300000)
    {x : Ω → ℕ} (hx : ∀ p, x p ≤ N)
    (avg : 𝔼 p, ((W (x p) - W 0 : ℕ) : ℝ) ≤ (q : ℝ) / scale) :
    𝔼 p, z ^ W (x p) ≤ z ^ rounded N W q := by
  have hz0 : 0 ≤ z := by linarith
  let M := W N - W 0
  let c : ℝ := 300000 / (300000 - M : ℝ)
  let k := (300000 * q) ⌈/⌉ (scale * (300000 - M))
  have hs : (0:ℝ) < scale := by norm_num [scale]
  have hm : 0 < (300000 - M : ℝ) := sub_pos.mpr (by exact_mod_cast hM)
  have hprice : (q : ℝ) / scale * c ≤ k := by
    have h : 300000 * q ≤ scale * (300000 - M) * k :=
      (ceilDiv_le_iff_le_mul (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hM))).mp le_rfl
    have h' := Nat.cast_le (α := ℝ) |>.mpr h
    push_cast [Nat.cast_sub (show M ≤ 300000 from hM.le)] at h'
    unfold c
    field_simp
    linarith
  have e (s : ℕ) : z ^ W s = z ^ W 0 * z ^ (W s - W 0) := by
    rw [← pow_add, Nat.add_sub_of_le (hW (Nat.zero_le _))]
  conv_lhs => enter [2, p]; rw [e]
  rw [← mul_expect, rounded, pow_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (ex_le_ex fun p => linear hz hu
    (Nat.sub_le_sub_right (hW (hx p)) _) hM).trans ?_
  rw [expect_add_distrib, Fintype.expect_const, ← expect_mul, ← expect_mul]
  have h : (𝔼 p, ((W (x p) - W 0 : ℕ) : ℝ)) * c ≤ k :=
    (mul_le_mul_of_nonneg_right avg (by unfold c; positivity)).trans hprice
  refine (add_le_add_right (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hz)) 1).trans ?_
  simpa only [add_sub_cancel] using one_add_mul_le_pow (show -2 ≤ z - 1 by linarith) k

/-- Price any growing bill as a function of the number of entries read.
It suffices that the increase in the bill stays below 300,000. -/
theorem moment {d N : ℕ} (hd : 1 < d) (hz : 1 ≤ z) (hu : z ≤ 1 + 1 / 300000)
    {W : ℕ → ℕ} (hW : Monotone W) (hM : W N - W 0 < 300000) (t : ℕ) :
    𝔼 p, z ^ W (Pair.used (R := Fin d) N t p) ≤ z ^ price d N W t := by
  have : NeZero d := ⟨by omega⟩
  exact moment_of_mean hz hu hW hM (fun _ => (card_filter_le _ _).trans (by simp))
    (mean hd N t hW)

/-- Read from the left first. Each input read costs one call in addition
to the work required to supply the requested child prefix. -/
def bill (A B : ℕ → ℕ) (s : ℕ) := s + A ((s+1)/2) + B (s/2)

theorem bill_mono {A B : ℕ → ℕ} (hA : Monotone A) (hB : Monotone B) :
    Monotone (bill A B) := by
  intro i j hij
  exact Nat.add_le_add (Nat.add_le_add hij
    (hA (Nat.div_le_div_right (Nat.add_le_add_right hij 1)))) (hB (Nat.div_le_div_right hij))

abbrev Labels (d N : ℕ) :=
  (Fin ((N+1)/2) → Fin d) × (Fin (N/2) → Fin d)

variable {L R : Type} [Fintype L] [Fintype R]

/-- Bounds on a child, indexed by its requested output count. -/
def Fits (z : ℝ) (C : ℕ → L → ℕ) (n : ℕ) (A : ℕ → ℕ) : Prop :=
  ∀ j ≤ n, 𝔼 x, z ^ C j x ≤ z ^ A j

/-- Fresh lists for this join, and a separate tape for each child. -/
def calls {d N : ℕ} (left : ℕ → L → ℕ) (right : ℕ → R → ℕ) (t : ℕ)
    (p : Labels d N × L × R) : ℕ :=
  let s := Pair.used N t p.1
  s + left ((s+1)/2) p.2.1 + right (s/2) p.2.2

/-- Condition on the parent reads before pricing the two prefixes.
The children may have different types and price tables. -/
theorem separate_map {d N : ℕ} {P : Type} [Fintype P]
    (label : P → Labels d N) (hz : 1 ≤ z)
    {left : ℕ → L → ℕ} {right : ℕ → R → ℕ} {A B : ℕ → ℕ}
    (hl : Fits z left ((N+1)/2) A) (hr : Fits z right (N/2) B)
    (t : ℕ) :
    𝔼 p : P × L × R, z ^ calls left right t (label p.1, p.2) ≤
      𝔼 p : P, z ^ bill A B (Pair.used N t (label p)) := by
  have hz0 : 0 ≤ z := by linarith
  rw [ex_prod]
  refine ex_le_ex fun p => ?_
  let s := Pair.used N t (label p)
  have h : s ≤ N := (card_filter_le _ _).trans (by simp)
  rw [ex_prod]
  simp only [calls, bill, pow_add, ← mul_expect, ← expect_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hl ((s+1)/2) (by omega)) (by positivity))
    (hr (s/2) (by omega)) (expect_nonneg fun _ _ => by positivity) (by positivity)

theorem separate {d N : ℕ} (hz : 1 ≤ z)
    {left : ℕ → L → ℕ} {right : ℕ → R → ℕ} {A B : ℕ → ℕ}
    (hl : Fits z left ((N+1)/2) A) (hr : Fits z right (N/2) B)
    (t : ℕ) :
    𝔼 p : Labels d N × L × R, z ^ calls left right t p ≤
      𝔼 p : Labels d N, z ^ bill A B (Pair.used N t p) := by
  exact separate_map (d := d) (N := N) id hz hl hr t

/-- Combine separate child prices into a monotone table for this join. -/
theorem compose {d N : ℕ} (hd : 1 < d) (hz : 1 ≤ z) (hu : z ≤ 1 + 1 / 300000)
    {left : ℕ → L → ℕ} {right : ℕ → R → ℕ} {A B : ℕ → ℕ}
    (hA : Monotone A) (hB : Monotone B)
    (hl : Fits z left ((N+1)/2) A) (hr : Fits z right (N/2) B)
    (hM : bill A B N - bill A B 0 < 300000) (t : ℕ) :
    𝔼 p : Labels d N × L × R, z ^ calls left right t p ≤
      z ^ price d N (bill A B) t :=
  (separate hz hl hr t).trans (moment hd hz hu (bill_mono hA hB) hM t)

namespace HT1

/-- Identify the candidate row by its depth in the public cap tables. -/
theorem row : (JoinTails.moduli 1).get 5 = 32 ∧
    (JoinTails.widths 1).get 5 = 344 ∧ (JoinTails.widths 1).get 6 = 140 := by
  decide

/-- Table of the join's own reads at each demand, before child costs. -/
def reads := price 32 280 id

theorem reads_mono : Monotone reads := price_mono (by decide) 280 id

set_option maxRecDepth 4096 in
theorem endpoints : reads 0 = 0 ∧ reads 344 = 219 := by
  exact ⟨price_zero 32 280 id, by decide +kernel⟩

theorem read_moment (hz : 1 ≤ z) (hu : z ≤ 1 + 1 / 300000) (t : ℕ) :
    𝔼 p : Labels 32 280, z ^ Pair.used 280 t p ≤ z ^ reads t :=
  moment (d := 32) (N := 280) (by decide) hz hu (W := id) monotone_id (by decide) t

/-- Fallback when only a single price is available per child. Both
full prices are charged even when few outputs are requested. -/
theorem with_caps (hz : 1 ≤ z) (hu : z ≤ 1 + 1 / 300000)
    {left : ℕ → L → ℕ} {right : ℕ → R → ℕ} {a b : ℕ}
    (hl : Fits z left 140 (fun _ => a)) (hr : Fits z right 140 (fun _ => b))
    {t : ℕ} (ht : t ≤ (JoinTails.widths 1).get 5) :
    𝔼 p : Labels 32 280 × L × R, z ^ calls left right t p ≤ z ^ (219 + a + b) := by
  have hz0 : 0 ≤ z := by linarith
  refine (separate (d := 32) (N := 280) hz hl hr t).trans ?_
  simp only [bill, pow_add, ← expect_mul]
  have h := (read_moment hz hu t).trans (pow_le_pow_right₀ hz
    ((reads_mono (ht.trans_eq row.2.1)).trans_eq endpoints.2))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)

/-- A two-tier child quote. Its validity for each child is a premise. -/
def tiers (j : ℕ) := if j ≤ 112 then 147 else 159

theorem tiers_mono : Monotone tiers := by
  intro i j h
  unfold tiers
  split_ifs <;> omega

set_option maxRecDepth 4096 in
theorem tier_price : price 32 280 (bill tiers tiers) 344 = 516 := by decide +kernel

theorem with_tiers (hz : 1 ≤ z) (hu : z ≤ 1 + 1 / 300000)
    {left : ℕ → L → ℕ} {right : ℕ → R → ℕ}
    (hl : Fits z left 140 tiers) (hr : Fits z right 140 tiers)
    {t : ℕ} (ht : t ≤ (JoinTails.widths 1).get 5) :
    𝔼 p : Labels 32 280 × L × R, z ^ calls left right t p ≤ z ^ 516 := by
  refine (compose (d := 32) (N := 280) (by decide) hz hu tiers_mono tiers_mono
    hl hr (by decide) t).trans (pow_le_pow_right₀ hz ?_)
  exact (price_mono (by decide : 1 < 32) 280 _ (ht.trans_eq row.2.1)).trans_eq tier_price

end HT1

#print axioms tail
#print axioms mean
#print axioms score_mono
#print axioms rounded_mono
#print axioms price_mono
#print axioms price_zero
#print axioms moment_of_mean
#print axioms moment
#print axioms bill_mono
#print axioms separate_map
#print axioms separate
#print axioms compose
#print axioms HT1.row
#print axioms HT1.reads_mono
#print axioms HT1.endpoints
#print axioms HT1.read_moment
#print axioms HT1.with_caps
#print axioms HT1.tiers_mono
#print axioms HT1.tier_price
#print axioms HT1.with_tiers
end Uniform2752.JoinPrice
