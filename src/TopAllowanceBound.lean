import TopAllowance

/-! A different overshoot threshold at each possible stopping time.
If the price is below a proposed line at a point, use the difference
to cover extra pairs there. Charge the binomial excess only above that
threshold. All fees and prices are rounded up at the root scale. -/

namespace Uniform2752.Top.Allowance
open RootRead Reuse Finset BigOperators ShrincsGolfCandidate.Match
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {m C : ℕ} [NeZero m]

private theorem more (k : ℕ) : Monotone (fun n => excess m n k) := by
  have nn (n k : ℕ) : 0 ≤ Reuse.tail m n k := by
    induction n generalizing k with
    | zero => cases k <;> simp [Reuse.tail]
    | succ n ih =>
      cases k with
      | zero => simp [Reuse.tail]
      | succ k =>
        rw [tail_succ]
        have hp : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
        have : 0 < (m:ℝ) := by positivity
        field_simp
        nlinarith [mul_nonneg (sub_nonneg.mpr hp) (ih (k+1)), ih k]
  refine monotone_nat_of_le_succ fun i => ?_
  rw [excess]
  exact le_add_of_nonneg_right (div_nonneg (nn _ _) (by positivity))

private theorem toll_le (n k : ℕ) : excess m n k ≤ (toll m n k:ℝ)/scale := by
  have mp : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  have e : (∑ i ∈ range n, Reuse.tail m i k) = (m:ℝ) * excess m n k := by
    induction n with
    | zero => simp [excess]
    | succ n ih =>
      rw [sum_range_succ, ih, excess, mul_add, mul_div_cancel₀ _ mp.ne']
  have eq := gap_eq (NeZero.pos m) n k
  rw [e, ← mul_assoc, ← pow_succ] at eq
  have d : (gap m n k:ℝ) ≤ ((gap m n k).toNat:ℝ) := by exact_mod_cast Int.self_le_toNat _
  rw [eq] at d
  rw [le_div_iff₀ positive]
  refine le_trans ?_ (Num.le_div_succ ((gap m n k).toNat * scale) (m^(n+1)) (pow_pos (NeZero.pos m) _))
  rw [Nat.cast_mul, Nat.cast_pow, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right d positive.le]

private theorem fee_le (a b : ℕ) (W : ℕ → ℕ) {i : ℕ} (hi : i < C+C) :
    excess m ((i+1)/2) (slack m a b W (i+1)) ≤ (fee m C a b W (i+1):ℝ)/scale := by
  unfold fee
  dsimp
  split
  · rename_i h
    rw [h]
    exact (more 26 (show (i+1)/2 ≤ C by omega)).trans (toll_le _ _)
  · exact toll_le _ _

private theorem major {a b n : ℕ} {W : ℕ → ℕ} (h : fits m a b W n = true)
    (i : ℕ) (hi : i ≤ n) :
    (W i:ℝ)/scale ≤ (a:ℝ)/scale + (b:ℝ)/(scale*(m:ℝ)) *
      ((pairs i:ℝ) - (m:ℝ) * slack m a b W i) := by
  have grid : W i*m ≤ a*m+b*pairs i := by
    induction n with
    | zero =>
      have hi : i = 0 := by omega
      subst i
      exact le_add_right (Nat.mul_le_mul_right m (Nat.le_of_ble_eq_true h))
    | succ n ih =>
      rw [fits, Bool.and_eq_true] at h
      by_cases e : i = n+1
      · subst i; exact Nat.le_of_ble_eq_true h.1
      · exact ih h.2 (by omega)
  have cap : slack m a b W i * (m*b) ≤ a*m+b*pairs i-W i*m :=
    (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  have chk : (slack m a b W i:ℝ) * ((m:ℝ)*b) + W i*(m:ℝ) ≤ (a:ℝ)*m+b*(pairs i:ℝ) := by
    exact_mod_cast (Nat.le_sub_iff_add_le grid).mp cap
  have mp : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  have sp := positive
  field_simp
  linarith only [chk]

omit [NeZero m] in
private theorem aggregate (a b : ℕ) (W : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range n, (fee m C a b W (i+1):ℝ)/scale =
      (totalFee m C a b W n:ℝ)/scale := by
  induction n with
  | zero => simp [totalFee]
  | succ n ih => rw [sum_range_succ, ih, totalFee, Nat.cast_add, add_div]

private theorem line_bound {a b u : ℕ} {W : ℕ → ℕ}
    (base : W 0 ≤ u) (h : fits m a b W (C+C) = true)
    (paid : a*scale+b*totalFee m C a b W (C+C) ≤ (u+b)*scale) (t : ℕ) :
    (𝔼 h : Tape C (Fin m), (W (reach h t):ℝ)/scale) ≤ ((u+b*t:ℕ):ℝ)/scale := by
  have sp := positive
  by_cases ht : 0 < t
  · have mp : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
    refine (tangent (a/ (scale:ℝ)) (b/((scale:ℝ)*m)) m (by positivity) mp.le
      (fun i => (W i:ℝ)/scale) same left right (b := 0) (C := C+C) ht
      (slack m a b W) (fun _ => by simp [left,right]) (major h) ?_
      (fun i => (fee m C a b W (i+1):ℝ)/scale) ?_).trans ?_
    · intro i hi
      simpa only [Fintype.card_fin, reach, arrival] using fairCell (R := Fin m) t i hi
    · intro i hi
      have eq := excessAt (R := Fin m) i hi (slack m a b W (i+1))
      simp only [Fintype.card_fin] at eq
      simpa only [arrival, Nat.zero_add] using eq.trans_le (fee_le a b W hi)
    · rw [aggregate, Nat.add_zero, Nat.cast_sub ht, Nat.cast_one, Nat.cast_add, Nat.cast_mul]
      have chk : (a:ℝ)*scale + b*(totalFee m C a b W (C+C):ℝ) ≤
          (u+(b:ℝ))*scale := by exact_mod_cast paid
      field_simp
      linarith only [chk]
  · have he : t = 0 := by omega
    simp [he, reach, tauH]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr base) sp.le

private theorem cost_bound {d : Data} {W : ℕ → ℕ} (ok : verify m C W d = true)
    (ne : d ≠ []) (t : ℕ) :
    (𝔼 h : Tape C (Fin m), (W (reach h t):ℝ)/scale) ≤ value (sheet d) t := by
  induction d with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨u,b,a⟩ := p
    rw [verify, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ok
    have e := line_bound (Nat.le_of_ble_eq_true ok.1.1.1) ok.1.1.2
      (Nat.le_of_ble_eq_true ok.1.2) t
    cases ps with
    | nil => exact e
    | cons p ps =>
      have rest := ih ok.2 (by simp)
      unfold value sheet at rest ⊢
      rw [List.map_cons, List.map_cons, cost, Nat.cast_min, ← min_div_div_right positive.le]
      exact le_min e rest

theorem moment {L R : ℕ → ℕ} {d : Data} (sz : C+C < 2^12)
    (ok : verify m C (work L R) d = true) (ne : d ≠ []) (t : ℕ) :
    Child.margin * (𝔼 h : Tape C (Fin m), Reuse.G z
      (fun i => (L i:ℝ)/scale) (fun i => (R i:ℝ)/scale) (reach h t)) ≤
      value (sheet d) t := by
  rw [mul_expect]
  refine (ex_le_ex fun h => ?_).trans (cost_bound ok ne t)
  have le : reach h t ≤ C+C := by
    unfold reach tauH
    exact (card_filter_le _ _).trans (by simp [left, right])
  have hz := zero_le_one.trans RootRead.one_le
  unfold work G
  refine le_trans ?_ (up_le _ _)
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) positive.le)
  exact (mul_le_mul
    ((pow_le_pow_left₀ hz Child.Deep.unit_le _).trans (power_le 12 _ _ (le.trans_lt sz)))
    (up_le _ _) (by positivity) (by positivity)).trans (up_le _ _)

#print axioms moment
end
end Uniform2752.Top.Allowance
