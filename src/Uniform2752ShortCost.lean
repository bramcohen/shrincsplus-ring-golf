import Alias29PortAll
import Alias29PortPairStop
import Uniform2752JoinTails
import ShrincsGolf.Parameters

/-! Honest lazy-scan cost at the first HT1 join above two short children.
The short children have deterministic costs on good inputs. The parent
price table uses a fresh pair of uniform lists at modulus 17 or fresh
uniform draws of at least 119 bits reduced modulo 17. -/

namespace Uniform2752.ShortCost
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Finset BigOperators

/-- Candidate depth-6 modulus, target and input width. -/
theorem row : (JoinTails.moduli 1).get 6 = 17 ∧
    (JoinTails.widths 1).get 6 = 140 ∧ (JoinTails.widths 1).get 7 = 81 := by
  decide

/-- Number of pairs after s alternating reads, left first. -/
def pairs (s : ℕ) := ((s + 1) / 2) * (s / 2)

/-- At modulus one every pair matches. Count the prefixes whose
next read is still needed, up to the two input caps. -/
def reads (n t : ℕ) := #{s ∈ range (n + n) | pairs s < t}

private theorem reads_mono (n : ℕ) : Monotone (reads n) := by
  intro i j hij
  exact card_le_card (fun _ hs => mem_filter.mpr
    ⟨(mem_filter.mp hs).1, lt_of_lt_of_le (mem_filter.mp hs).2 hij⟩)

def small := join 0 9 (tip 3) (tip 3)
def child := join 0 81 small small

/-- Calls below a short child for any number of requested outputs. -/
def childCalls (t : ℕ) :=
  let u := reads 9 t
  u + reads 3 ((u + 1) / 2) + reads 3 (u / 2)

/-- Work below the parent if it reads s elements of its two lists. -/
def work (s : ℕ) := s + childCalls ((s + 1) / 2) + childCalls (s / 2)

private theorem child_mono : Monotone childCalls := by
  intro i j h
  have le := reads_mono 9 h
  exact Nat.add_le_add (Nat.add_le_add le
    (reads_mono 3 (Nat.div_le_div_right (Nat.add_le_add_right le 1))))
      (reads_mono 3 (Nat.div_le_div_right le))

theorem work_mono : Monotone work := by
  intro i j h
  exact Nat.add_le_add (Nat.add_le_add h
    (child_mono (Nat.div_le_div_right (Nat.add_le_add_right h 1))))
      (child_mono (Nat.div_le_div_right h))

theorem full : childCalls 81 = 30 ∧ work 162 = 222 := by decide +kernel

section tree
variable {N V : Type} [Nonempty N] (π : V → N) (res : ∀ b, N → Fin (2^b))

private theorem unit_reads (n t : ℕ) (xs ys : List N) (hx : xs.length = n)
    (hy : ys.length = n) : tauH (eqr (res 0)) xs ys t = reads n t := by
  classical
  let f (zs : List N) (i : ℕ) := zs[i]?.getD (Classical.arbitrary N)
  have e (zs : List N) (hz : zs.length = n) : (List.range n).map (f zs) = zs := by
    apply List.ext_getElem (by simp [hz])
    intro i _ hi
    simp [f, List.getElem?_eq_getElem hi]
  unfold tauH reads
  rw [hx, hy]
  congr 1
  refine filter_congr fun s hs => ?_
  have h := disc_length (eqr (res 0)) (f xs) (f ys) n s (mem_range.mp hs).le
  rw [e xs hx, e ys hy] at h
  have all (x y : N) : eqr (res 0) x y = true :=
    decide_eq_true (Subsingleton.elim (α := Fin 1) _ _)
  simp [h, all, pairs]

private theorem small_calls (o : Orc N V small) (t : ℕ) :
    lzy π res small t o = reads 3 t := by
  exact unit_reads res 3 t (vls π res (tip 3) o.1) (vls π res (tip 3) o.2)
    (by rw [vls, List.length_map]; exact List.length_finRange)
    (by rw [vls, List.length_map]; exact List.length_finRange)

variable [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]

/-- The public lazy recursion realizes every entry of the child table.
Good inputs ensure both nine-entry lists are available. -/
theorem child_calls (o : Orc N V child) (good : Goodn π res child o) (t : ℕ) :
    lzy π res child t o = childCalls t := by
  obtain ⟨gl, gr⟩ := good.1
  have hl : (vls π res small o.1).length = 9 := by
    rw [vls, List.length_map, Goodn.len π res gl]
    rfl
  have hr : (vls π res small o.2).length = 9 := by
    rw [vls, List.length_map, Goodn.len π res gr]
    rfl
  let u := tauH (eqr (res 0)) (vls π res small o.1) (vls π res small o.2) t
  have hu : u = reads 9 t := unit_reads res _ _ _ _ hl hr
  change u + lzy π res small ((u + 1) / 2) o.1.1 + lzy π res small (u / 2) o.2.1 = _
  rw [hu, small_calls π res, small_calls π res]
  rfl
end tree

/-- Fixed-point denominator for upper bounds on stop tails. -/
def scale : ℕ := 2^24

/-- For p pairs and threshold t, the centered gap times 17 is
p − 17(t − 1), and the variance times 17² is 16p. On the left of
the mean, truncate the gap to zero and use the trivial bound. -/
def weight (p t : ℕ) : ℕ :=
  if t = 0 then 0 else if p = 0 then scale else
  (16 * p * scale) / (16 * p + (p - 17 * (t - 1)) ^ 2) + 1

private theorem weight_mono (p : ℕ) : Monotone (weight p) := by
  intro i j h
  by_cases hi : i = 0
  · simp [weight, hi]
  have hj : j ≠ 0 := by omega
  by_cases hp : p = 0
  · simp [weight, hi, hj, hp]
  simp only [weight, hi, hj, hp, if_false]
  apply Nat.add_le_add_right
  apply Nat.div_le_div_left _ (by positivity)
  apply Nat.add_le_add_left
  exact Nat.pow_le_pow_left (Nat.sub_le_sub_left (Nat.mul_le_mul_left 17
    (Nat.sub_le_sub_right h 1)) p) _

theorem tail_le (n m t : ℕ) :
    pT (Fin 17) n m t ≤ (weight (n*m) t : ℝ) / scale := by
  have hs : (0:ℝ) < scale := by norm_num [scale]
  by_cases ht : t = 0
  · simp [ht, pT, pr, weight]
  have one : pT (Fin 17) n m t ≤ 1 := pr_le_one _
  by_cases hp : n*m = 0
  · simpa [weight, ht, hp, hs.ne'] using one
  simp only [weight, ht, hp, if_false]
  let v := 16 * (n * m)
  let d := n * m - 17 * (t - 1)
  have hv : 0 < v := by unfold v; positivity
  have hq := Num.le_div_succ (v * scale) (v + d^2) (by positivity)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] at hq
  refine (le_div_iff₀ hs).mpr (le_trans ?_ hq)
  rw [mul_div_right_comm]
  apply mul_le_mul_of_nonneg_right _ hs.le
  by_cases h : 17 * (t - 1) < n * m
  · have hgap : (d : ℝ) = n * (m:ℝ) - 17 * (t - 1 : ℝ) := by
      unfold d
      rw [Nat.cast_sub h.le, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ t)]
      norm_num
    have pos : (0:ℝ) < d := by exact_mod_cast Nat.sub_pos_of_lt h
    have tail := cantelli (R := Fin 17) n m t (n * m / 17)
      (n * m / 17 * (1 - 1/17)) (by simp) (by simp) (by linarith)
    refine tail.trans (le_of_eq ?_)
    have hv' : (v:ℝ) = 16 * (n * (m:ℝ)) := by simp [v]
    rw [hv', hgap]
    rw [← mul_div_mul_left _ _ (by norm_num : (289:ℝ) ≠ 0)]
    congr 1 <;> ring
  · have hd : d = 0 := Nat.sub_eq_zero_of_le (le_of_not_gt h)
    simpa [hd, show (v:ℝ) ≠ 0 by positivity] using one

/-- Upper bound for expected calls, multiplied by `scale`. -/
def score (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => score t s + (work (s+1) - work s) * weight (pairs s) t

private theorem score_mono (s : ℕ) : Monotone (fun t => score t s) := by
  intro i j h
  induction s with
  | zero => exact le_rfl
  | succ s ih => exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (weight_mono _ h))

abbrev Labels := (Fin 81 → Fin 17) × (Fin 81 → Fin 17)

/-- The parent reads at most 162 entries. Both children are charged
for the number of their outputs that it actually reads. -/
def calls (t : ℕ) (p : Labels) := work (Pair.used 162 t p)

theorem expected (t : ℕ) :
    𝔼 p, (calls t p : ℝ) ≤ (score t 162 : ℝ) / scale := by
  have h := Pair.ex_used_le (R := Fin 17) 162 t (fun s => (work s : ℝ))
    (fun s => (weight (pairs s) t : ℝ) / scale)
    (fun _ _ h => Nat.cast_le.mpr (work_mono h)) (fun _ _ => tail_le _ _ _)
  refine h.trans_eq ?_
  have total (k : ℕ) :
      (work 0 : ℝ) + ∑ s ∈ range k,
        ((work (s+1) : ℝ) - work s) * ((weight (pairs s) t : ℝ) / scale) =
      (score t k : ℝ) / scale := by
    induction k with
    | zero => simp [score, show work 0 = 0 by decide]
    | succ k ih =>
      rw [sum_range_succ, ← add_assoc, ih, score, Nat.cast_add, Nat.cast_mul,
        Nat.cast_sub (work_mono (Nat.le_succ k)), add_div, mul_div_assoc]
  exact total 162

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem top_score : score 140 162 = 2652763760 := by decide +kernel

/-- At most 222 calls even if the scan exhausts both lists. -/
theorem calls_le (t : ℕ) (p : Labels) : calls t p ≤ 222 := by
  refine (work_mono (show Pair.used 162 t p ≤ 162 from ?_)).trans_eq full.2
  exact (card_filter_le _ _).trans (by simp)

/-- One unit of the fixed-point scale pays for incomplete blocks on a
raw tape. No read is needed for zero outputs. -/
def allowance (t : ℕ) := score t 162 + min t 1

abbrev Tape (N : ℕ) := Fin 162 → Fin N

/-- Split the 162 coordinates into 81 on the left and 81 on the right. -/
def split : Tape 17 ≃ Labels :=
  ((finSumFinEquiv (m := 81) (n := 81)).symm.arrowCongr (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

def labels {N : ℕ} (ω : Tape N) : Labels :=
  split fun j => ⟨(ω j).val % 17, Nat.mod_lt _ (by decide)⟩

/-- Pay the full scan on any incomplete block. Otherwise the padded
residues agree at every address, so the entire stopped scan agrees. -/
theorem raw_expected {N : ℕ} (hN : 2^119 ≤ N) (t : ℕ) :
    𝔼 ω : Tape N, (calls t (labels ω) : ℝ) ≤ (allowance t : ℝ) / scale := by
  classical
  by_cases ht : t = 0
  · subst t
    have e (p : Labels) : calls 0 p = 0 := by
      simp [calls, Pair.used, show work 0 = 0 by decide]
    simp only [e, Nat.cast_zero, expect_const_zero]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have pos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have : Nonempty (Fin N) := ⟨⟨0, pos⟩⟩
  let bad (ω : Tape N) := ∃ j, ¬(ω j).val / 17 < N / 17
  have hb : 222 * pr bad ≤ 1 / (scale : ℝ) := by
    have u := pr_exists univ (fun j (ω : Tape N) => ¬(ω j).val / 17 < N / 17)
      _ fun j _ => JoinTails.incomplete_coord pos (by decide : 0 < 17) j
    simp only [mem_univ, true_and, card_univ, Fintype.card_fin] at u
    have hn : (2:ℝ)^119 ≤ N := by exact_mod_cast hN
    calc
      _ ≤ 222 * ((162:ℕ) * (17 * (1 / (N:ℝ)))) := by
          simpa only [Nat.cast_ofNat] using mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 222)
      _ ≤ 222 * (162 * (17 * (1 / (2:ℝ)^119))) := by push_cast; gcongr
      _ ≤ _ := by norm_num [scale]
  let e : Tape N × Tape 17 ≃ Tape N × Tape 17 :=
    (JoinTails.residueDraw 1 6 pos (univ : Finset (Fin 162)) ∅).split
  let F (ω : Tape N) : ℝ := calls t (labels ω)
  let G (r : Tape 17) : ℝ := calls t (split r)
  let I (ω : Tape N) : ℝ := if bad ω then 1 else 0
  have same (ω : Tape N) (z : Tape 17) (h : ¬bad ω) :
      F ω = G (e (ω, z)).2 := by
    have eq : (e (ω, z)).2 = fun j => ⟨(ω j).val % 17, Nat.mod_lt _ (by decide)⟩ := by
      funext j
      apply Fin.ext
      exact JoinTails.residueDraw_at 1 6 pos univ ∅ ω z j
        (of_not_not fun hj => h ⟨j, hj⟩)
    simp only [G, eq, F, labels]
  have ideal : 𝔼 p, G (e p).2 = 𝔼 p, (calls t p : ℝ) :=
    (ex_equiv e (fun p => G p.2)).trans ((ex_snd (Ω := Tape N) G).trans
      (ex_equiv split (fun p => (calls t p : ℝ))))
  have bound : 𝔼 ω, F ω ≤ (𝔼 p, (calls t p : ℝ)) + 222 * pr bad := by
    have hi : pr bad = 𝔼 ω, I ω := by
      unfold pr
      exact expect_congr rfl fun _ _ => by unfold I; congr
    rw [← ex_fst (Ω' := Tape 17) F, ← ideal, hi, ← ex_fst (Ω' := Tape 17) I,
      mul_expect, ← expect_add_distrib]
    apply ex_le_ex
    rintro ⟨ω,z⟩
    by_cases h : bad ω
    · simp only [I, if_pos h, mul_one]
      apply le_add_of_nonneg_of_le (Nat.cast_nonneg _)
      unfold F
      exact_mod_cast calls_le t (labels ω)
    · simp only [I, if_neg h, mul_zero, add_zero, same ω z h, le_refl]
  refine bound.trans ((add_le_add (expected t) hb).trans_eq ?_)
  rw [allowance, min_eq_right (by omega : 1 ≤ t), Nat.cast_add, Nat.cast_one, add_div]

/-- A monotone table in integral call-equivalents. The factor 1001/1000
bounds the slope of the exponential throughout the 222-call range. -/
def price (t : ℕ) := (1001 * allowance t + 1000 * scale - 1) / (1000 * scale)

theorem price_mono : Monotone price := by
  intro i j h
  exact Nat.div_le_div_right (Nat.sub_le_sub_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left 1001
      (Nat.add_le_add (score_mono 162 h) (min_le_min_right 1 h))) _) 1)

theorem price_zero : price 0 = 0 := by
  have h (s : ℕ) : score 0 s = 0 := by
    induction s with
    | zero => rfl
    | succ s ih => simp [score, ih, weight]
  rw [price, allowance, h]
  decide

theorem price_full : price 140 = 159 := by
  rw [price, allowance, top_score]
  decide

private theorem price_covers (t : ℕ) :
    (allowance t : ℝ) / scale * (1001 / 1000) ≤ price t := by
  have h : 1001 * allowance t ≤ price t * (1000 * scale) := by
    have hi := (Nat.div_lt_iff_lt_mul (by decide : 0 < 1000 * scale)).mp
      (show (1001 * allowance t + 1000 * scale - 1) / (1000 * scale) < price t + 1 from
        Nat.lt_succ_self (price t))
    rw [Nat.succ_mul (price t)] at hi
    omega
  have hs : (0:ℝ) < scale := by norm_num [scale]
  field_simp
  rw [Nat.mul_comm 1001, Nat.mul_comm (price t), Nat.mul_comm 1000] at h
  exact_mod_cast h

/-- The rate for the repository's signing compression budget. -/
noncomputable def rate : ℝ := 2 ^ ((16:ℝ) / ShrincsGolf.BUDGET_SIGN)

theorem rate_bounds : 1 ≤ rate ∧ rate ≤ 1 + 1 / 300000 := by
  refine ⟨Real.one_le_rpow (by norm_num) (by positivity), ?_⟩
  have double : (2:ℝ) ≤ (1 + 1 / 300000)^225000 := by
    have h : (21:ℝ)/20 ≤ (1 + 1 / 300000)^15000 :=
      le_trans (by norm_num) (one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/300000) 15000)
    refine le_trans (b := ((21:ℝ)/20)^15) (by norm_num) ?_
    rw [show 225000 = 15000 * 15 by decide, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) h _
  apply le_of_pow_le_pow_left₀ (by decide : ShrincsGolf.BUDGET_SIGN ≠ 0) (by positivity)
  have e : rate ^ ShrincsGolf.BUDGET_SIGN = (2:ℝ)^16 := by
    rw [rate, ← Real.rpow_mul_natCast (by norm_num)]
    norm_num [ShrincsGolf.BUDGET_SIGN]
  rw [e]
  refine le_trans (pow_le_pow_left₀ (by norm_num) double 16) ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by decide)

private theorem linear (w : ℕ) (hw : w ≤ 222) :
    rate ^ w ≤ 1 + (w:ℝ) * (1001 / 1000) * (rate - 1) := by
  induction w with
  | zero => simp
  | succ w ih =>
    obtain ⟨hl, hu⟩ := rate_bounds
    have h : rate ^ w ≤ 1001 / 1000 :=
      calc
        _ ≤ (1 + 1 / 300000 : ℝ)^w := pow_le_pow_left₀ (by linarith) hu _
        _ ≤ (1 + 1 / 300000 : ℝ)^222 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ _ := by norm_num
    rw [pow_succ, Nat.cast_succ]
    linarith [ih (by omega), mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hl)]

private theorem moment_le {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → ℕ) (t : ℕ)
    (bound : ∀ p, f p ≤ 222) (mean : 𝔼 p, (f p : ℝ) ≤ (allowance t : ℝ) / scale) :
    𝔼 p, rate ^ f p ≤ rate ^ price t := by
  have nonneg := sub_nonneg.mpr rate_bounds.1
  refine (ex_le_ex fun p => linear _ (bound p)).trans ?_
  rw [expect_add_distrib, Fintype.expect_const, ← expect_mul, ← expect_mul]
  have h := (mul_le_mul_of_nonneg_right mean (by norm_num : (0:ℝ) ≤ 1001 / 1000)).trans
    (price_covers t)
  refine (add_le_add_right (mul_le_mul_of_nonneg_right h nonneg) 1).trans ?_
  simpa only [add_sub_cancel] using one_add_mul_le_pow
    (show -2 ≤ rate - 1 by linarith) (price t)

theorem moment (t : ℕ) :
    𝔼 p : Labels, rate ^ calls t p ≤ rate ^ price t := by
  apply moment_le _ _ (calls_le t)
  refine (expected t).trans ?_
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) (by positivity)

/-- The same prices hold for independent raw draws, including 119- or
120-bit draws, reduced modulo 17. -/
theorem raw_moment {N : ℕ} (hN : 2^119 ≤ N) (t : ℕ) :
    𝔼 ω : Tape N, rate ^ calls t (labels ω) ≤ rate ^ price t := by
  have : Nonempty (Fin N) := ⟨⟨0, lt_of_lt_of_le (by positivity) hN⟩⟩
  exact moment_le _ _ (fun _ => calls_le t _) (raw_expected hN t)

/-- The conditional cost table applied to the actual lazy recursions
of two available short children, including all their descendants. -/
theorem local_moment {N V : Type} [Nonempty N] [Fintype N] [DecidableEq N]
    [Fintype V] [DecidableEq V] (π : V → N) (res : ∀ b, N → Fin (2^b))
    (left right : Orc N V child) (gl : Goodn π res child left)
    (gr : Goodn π res child right) (t : ℕ) :
    𝔼 p : Labels, rate ^ (let s := Pair.used 162 t p
      s + lzy π res child ((s+1)/2) left + lzy π res child (s/2) right) ≤
      rate ^ price t := by
  simp only [child_calls π res left gl, child_calls π res right gr]
  exact moment t

theorem full_bound {t : ℕ} (ht : t ≤ 140) :
    𝔼 p : Labels, rate ^ calls t p ≤ rate ^ 159 :=
  (moment t).trans (pow_le_pow_right₀ rate_bounds.1 ((price_mono ht).trans_eq price_full))

/-- Full candidate bound, with the actual child calls and fresh raw
draws for the parent. The cap is the depth-6 entry of HT1. -/
theorem raw_full_bound {N V : Type} [Nonempty N] [Fintype N] [DecidableEq N]
    [Fintype V] [DecidableEq V] (π : V → N) (res : ∀ b, N → Fin (2^b))
    (left right : Orc N V child) (gl : Goodn π res child left)
    (gr : Goodn π res child right) {k t : ℕ} (hk : 2^119 ≤ k)
    (ht : t ≤ (JoinTails.widths 1).get 6) :
    𝔼 ω : Tape k, rate ^ (let s := Pair.used 162 t (labels ω)
      s + lzy π res child ((s+1)/2) left + lzy π res child (s/2) right) ≤
      rate ^ 159 := by
  simp only [child_calls π res left gl, child_calls π res right gr]
  exact (raw_moment hk t).trans (pow_le_pow_right₀ rate_bounds.1
    ((price_mono (ht.trans_eq row.2.1)).trans_eq price_full))

#print axioms row
#print axioms work_mono
#print axioms full
#print axioms child_calls
#print axioms tail_le
#print axioms expected
#print axioms top_score
#print axioms calls_le
#print axioms raw_expected
#print axioms price_mono
#print axioms price_zero
#print axioms price_full
#print axioms rate_bounds
#print axioms moment
#print axioms raw_moment
#print axioms local_moment
#print axioms full_bound
#print axioms raw_full_bound
end Uniform2752.ShortCost
