import TopChildPrice
import TreeCost2752

/-! At the bottom of HT3, two levels of all-match joins have an
exact charge for each demand. Evaluate that charge before bounding
the expectation of the parent scan. -/

namespace Uniform2752.Top.Child.Deep
open RootRead Reuse Finset BigOperators ShrincsGolfCandidate.Match
open Trees
open TreeCost (bound)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 3500000
noncomputable section

/-- The short branch starts at positions 103..127, the long one at
128..205. Both end at the five-entry leaves. -/
def short := full (full (.leaf 5) 14) 144
def long := full (full (.leaf 5) 13) 140

def two (p : Shape) (s : ℕ) := JoinPrice.bill (bound p) (bound p) s
def mixed (s : ℕ) := JoinPrice.bill id (bound short) s

def unitPrice := 18447261662779224064
def covers (W : ℕ → ℕ) (l : Line) : ℕ → Bool
  | 0 => true
  | n+1 => decide (W n < 2^10) &&
    Nat.ble (power 10 unitPrice (W n)*l.scale) (l.intercept+l.slope*pairs n) && covers W l n

structure Price (C q : ℕ) (W : ℕ → ℕ) : Prop where
  proof : ∃ k a b : ℕ, Reuse.fits 1 16 C k 15 = true ∧ 0 < a ∧ 15*b ≤ a ∧
    rate a scale q ∧ rate (a+b) a 1 ∧ covers W (line 16 15 a b) (C+C+1) = true

theorem short_row : Price 144 70 (two short) := by
  refine ⟨15,18483010384988938240,518606649580766,?_⟩
  unfold rate
  decide +kernel

theorem long_row : Price 140 70 (two long) := by
  refine ⟨14,18483010384988938240,518606649580766,?_⟩
  unfold rate
  decide +kernel

theorem mixed_row : Price 144 73 mixed := by
  refine ⟨15,18484566248593715200,518650304872543,?_⟩
  unfold rate
  decide +kernel

private theorem unit_le : z ≤ (unitPrice:ℝ)/scale := by
  have hz := zero_le_one.trans RootRead.one_le
  rw [← pow_le_pow_iff_left₀ hz (by positivity) (by decide : 2 ≠ (0:ℕ))]
  exact z_squared.trans (by norm_num [once, unitPrice, scale])

private theorem covers_le {W : ℕ → ℕ} {l : Line} (pos : 0 < l.scale)
    {n : ℕ} (ok : covers W l n = true) (i : ℕ) (hi : i < n) :
    z ^ W i ≤ l.f scale (pairs i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [covers, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases e : i = n
    · subst i
      have r : (power 10 unitPrice (W n):ℝ)*l.scale ≤ (l.intercept:ℝ) + l.slope*pairs n :=
        by exact_mod_cast Nat.le_of_ble_eq_true ok.1.2
      have sp := positive
      have lp : 0 < (l.scale:ℝ) := by exact_mod_cast pos
      refine (pow_le_pow_left₀ (zero_le_one.trans RootRead.one_le) unit_le _).trans
        ((power_le _ _ _ ok.1.1).trans ?_)
      unfold Line.f
      field_simp
      linarith only [r]
    · exact ih ok.2 (by omega)

theorem Price.moment {C q : ℕ} {W : ℕ → ℕ} (p : Price C q W)
    (hc : 0 < C) (zero : W 0 = 0) (t : ℕ) :
    (𝔼 h : TreeCost.Lists 16 C, z ^ W (Pair.used (C+C) t h)) ≤ z^(q+t) := by
  by_cases ht : 0 < t
  · rw [← ex_equiv (ordered C 16)]
    simp_rw [same_reads]
    rcases p.proof with ⟨k,a,b,ok,ha,hd,cost,slope,checked⟩
    have work := overhead_ok (by decide : 0 < 16) (by decide : 0 < 1) ok ht
    rw [Nat.cast_one, div_one] at work
    refine (envelope (b := k) scale (by decide) hc ht (line 16 15 a b) (by change 0 < 16; decide)
      (fun i => z ^ W i) ?_).trans (Child.bill (by decide) ha hd cost slope work)
    exact fun i _ hi => covers_le (l := line 16 15 a b) (by change 0 < 16; decide)
      checked i (by omega)
  · have he : t = 0 := by omega
    simp [he, Pair.used, zero]
    exact one_le_pow₀ RootRead.one_le


/-- A fixed choice of the full tapes suffices, since the costs at
modulus one are independent of all labels. -/
theorem full_cost {C q : ℕ} {p : Shape} (h : TreeCost.allFull p)
    (pay : Price C q (two p)) (hc : 0 < C) (hz : two p 0 = 0)
    (x y : TreeCost.Tape p) (t : ℕ) :
    (𝔼 r : TreeCost.Lists 16 C, z ^ JoinPrice.bill
      (fun u => TreeCost.calls p u x) (fun u => TreeCost.calls p u y)
      (Pair.used (C+C) t r)) ≤ z^(q+t) := by
  simp_rw [TreeCost.calls_eq h]
  exact pay.moment hc hz t

theorem mixed_cost (t : ℕ) :
    (𝔼 r : TreeCost.Lists 16 144, 𝔼 l : TreeCost.Lists 16 140,
      let i := Pair.used (144+144) t r
      z ^ (i + two long (Pair.used (140+140) ((i+1)/2) l) + bound short (i/2))) ≤
      z^(143+t) := by
  have h := mixed_row.moment (by decide) (by decide +kernel) t
  have hz := zero_le_one.trans RootRead.one_le
  rw [show 143+t = 70+(73+t) by omega, pow_add z 70]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (pow_nonneg hz 70))
  rw [mul_expect]
  refine ex_le_ex fun r => ?_
  generalize Pair.used (144+144) t r = i
  have l := long_row.moment (by decide) (by decide +kernel) ((i+1)/2)
  simp only [pow_add, ← expect_mul, ← mul_expect]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l
    (pow_nonneg hz i)) (pow_nonneg hz (bound short (i/2)))).trans_eq ?_
  simp only [mixed, JoinPrice.bill, id, pow_add]
  ring

#print axioms full_cost
#print axioms mixed_cost

#print axioms short_row
#print axioms long_row
#print axioms mixed_row
#print axioms Price.moment

end
end Uniform2752.Top.Child.Deep
