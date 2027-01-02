import Uniform2754ChainWarmProofTraceShadowFold
import Uniform2752WalkGuardSample
import Uniform2752WalkGuardSums
namespace WarmCore.Intake.Light
section
open Polynomial

def Dom (p r : ℕ[X]) : Prop := ∀ n, p.coeff n ≤ r.coeff n

theorem Dom.refl (p : ℕ[X]) : Dom p p := fun _ => Nat.le_refl _

theorem Dom.trans {p r s : ℕ[X]} (h : Dom p r) (h' : Dom r s) : Dom p s :=
  fun n => Nat.le_trans (h n) (h' n)

theorem Dom.add_right (p s : ℕ[X]) : Dom p (p + s) := by
  intro n
  rw [coeff_add]
  exact Nat.le_add_right _ _

theorem Dom.mul {p p' r r' : ℕ[X]} (h : Dom p p') (h' : Dom r r') : Dom (p * r) (p' * r') := by
  intro n
  rw [coeff_mul, coeff_mul]
  exact Finset.sum_le_sum fun x _ => Nat.mul_le_mul (h _) (h' _)

theorem Dom.pow {p r : ℕ[X]} (h : Dom p r) (N : ℕ) : Dom (p ^ N) (r ^ N) := by
  induction N with
  | zero => rw [pow_zero, pow_zero]; exact Dom.refl _
  | succ N ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem Dom.C_mul {p r : ℕ[X]} (c : ℕ) (h : Dom p r) : Dom (C c * p) (C c * r) := by
  intro n
  rw [coeff_C_mul, coeff_C_mul]
  exact Nat.mul_le_mul_left _ (h n)

theorem coeff_linpow_nat (s N : ℕ) : ∀ n, ((1 + C s * X) ^ N).coeff n = N.choose n * s ^ n := by
  induction N with
  | zero =>
    intro n
    cases n with
    | zero => simp
    | succ n => simp [Polynomial.coeff_one]
  | succ N ih =>
    intro n
    have e : (1 + C s * X) ^ (N+1) =
        (1 + C s * X) ^ N + ((1 + C s * X) ^ N * C s) * X := by
      rw [pow_succ]; ring
    cases n with
    | zero =>
      rw [e, coeff_add, coeff_mul_X_zero, ih]
      simp
    | succ n =>
      rw [e, coeff_add, coeff_mul_X, coeff_mul_C, ih, ih, Nat.choose_succ_succ]
      ring

theorem four_eq : (1 + 4 * X : ℕ[X]) = 1 + C 4 * X := by simp

theorem coeff_four_pow (N n : ℕ) : ((1 + 4 * X : ℕ[X]) ^ N).coeff n = N.choose n * 4 ^ n := by
  rw [four_eq]
  exact coeff_linpow_nat 4 N n

theorem lin_two : Dom (1 + 2 * X : ℕ[X]) (1 + 4 * X) := by
  have e : (1 + 4 * X : ℕ[X]) = (1 + 2 * X) + 2 * X := by ring
  rw [e]
  exact Dom.add_right _ _

theorem lin_slope (a b : ℕ) (hb : b ≤ 4 * a) :
    Dom (C a + C b * X : ℕ[X]) (C a * (1 + 4 * X)) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hb
  have e : (C a * (1 + 4 * X) : ℕ[X]) = (C a + C b * X) + C d * X := by
    have h4 : (C (4 * a) : ℕ[X]) = 4 * C a := by simp
    have h5 : (C a * (1 + 4 * X) : ℕ[X]) = C a + C (4 * a) * X := by rw [h4]; ring
    rw [h5, hd, map_add]
    ring
  rw [e]
  exact Dom.add_right _ _
end
section
open Polynomial

/-- The total weight of an input row. -/
def wsum (W : Occupancy) (q k i g F G : Nat) : Nat :=
  ∑ c ∈ Finset.range (q-(k+i+g)+1), ∑ C ∈ Finset.range (min c 1+1), W k i g c F G C

theorem term_dom (w : ℕ) (F0 Q R : ℕ[X]) (h : Dom (F0 * Q) R) (n : ℕ) :
    (F0 * (C w * Q)).coeff n ≤ w * R.coeff n := by
  rw [mul_left_comm, coeff_C_mul]
  exact Nat.mul_le_mul_left _ (h n)

theorem fold_dom (W : Occupancy) (q a b k i g0 F G0 n : ℕ) (hG : G0 ≤ g0) (hb : b ≤ 4 * a)
    (hp : k + i + g0 ≤ q) :
    (((1 + 4 * X) ^ G0 * (1 + 2 * X) ^ (g0 - G0)) * foldPoly W q a b k i g0 F G0).coeff n ≤
      wsum W q k i g0 F G0 * (a ^ (q - (k + i + g0)) * ((q - (k + i)).choose n * 4 ^ n)) := by
  unfold foldPoly wsum
  generalize hpdef : q - (k + i + g0) = p
  rw [Finset.mul_sum, finset_sum_coeff, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro c hc
  rw [Finset.mul_sum, finset_sum_coeff, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro C hC
  have hc' : c ≤ p := by have := Finset.mem_range.mp hc; omega
  have hC' : C ≤ c := by have := Finset.mem_range.mp hC; omega
  have hq : q - (k + i + g0 + c) = p - c := by omega
  rw [hq]
  have d1 : Dom ((1 + 4 * X : ℕ[X]) ^ G0 * (1 + 2 * X) ^ (g0 - G0))
      ((1 + 4 * X) ^ G0 * (1 + 4 * X) ^ (g0 - G0)) :=
    Dom.mul (Dom.pow (Dom.refl _) G0) (Dom.pow lin_two (g0 - G0))
  have d2 : Dom ((1 + 4 * X : ℕ[X]) ^ C * ((1 + 2 * X) ^ (c - C) * (Polynomial.C a + Polynomial.C b * X) ^ (p - c)))
      ((1 + 4 * X) ^ C * ((1 + 4 * X) ^ (c - C) * (Polynomial.C a * (1 + 4 * X)) ^ (p - c))) :=
    Dom.mul (Dom.refl _) (Dom.mul (Dom.pow lin_two _) (Dom.pow (lin_slope a b hb) _))
  have e : ((1 + 4 * X : ℕ[X]) ^ G0 * (1 + 4 * X) ^ (g0 - G0)) *
      ((1 + 4 * X) ^ C * ((1 + 4 * X) ^ (c - C) * (Polynomial.C a * (1 + 4 * X)) ^ (p - c))) =
      Polynomial.C (a ^ (p - c)) * (1 + 4 * X) ^ (g0 + p) := by
    have h1 : g0 + p = (G0 + (g0 - G0)) + (C + ((c - C) + (p - c))) := by omega
    rw [map_pow, mul_pow, h1]
    ring
  have dom : Dom (((1 + 4 * X : ℕ[X]) ^ G0 * (1 + 2 * X) ^ (g0 - G0)) *
      ((1 + 4 * X) ^ C * ((1 + 2 * X) ^ (c - C) * (Polynomial.C a + Polynomial.C b * X) ^ (p - c))))
      (Polynomial.C (a ^ (p - c)) * (1 + 4 * X) ^ (g0 + p)) := by
    rw [← e]
    exact Dom.mul d1 d2
  refine Nat.le_trans (term_dom _ _ _ _ dom n) ?_
  rw [coeff_C_mul, coeff_four_pow]
  have hE : g0 + p = q - (k + i) := by omega
  have ha : a ^ c * a ^ (p - c) = a ^ p := by
    rw [← pow_add]
    congr 1
    omega
  rw [hE]
  refine Nat.le_of_eq ?_
  rw [← ha]
  ring
end
section
open Polynomial WarmCore.Token

theorem coeff_two_pow (N n : ℕ) : ((1 + 2 * X : ℕ[X]) ^ N).coeff n = N.choose n * 2 ^ n := by
  have e : (1 + 2 * X : ℕ[X]) = 1 + Polynomial.C 2 * X := by simp
  rw [e]
  exact coeff_linpow_nat 2 N n

theorem feed_mult_le (G0 g0 h t : ℕ) (hh : h ≤ t) :
    G0.choose h * 4 ^ h * ((g0 - G0).choose (t - h) * 2 ^ (t - h)) ≤
      ((1 + 4 * X : ℕ[X]) ^ G0 * (1 + 2 * X) ^ (g0 - G0)).coeff t := by
  rw [coeff_mul]
  have hm : (h, t - h) ∈ Finset.antidiagonal t := by
    rw [Finset.mem_antidiagonal]; omega
  calc G0.choose h * 4 ^ h * ((g0 - G0).choose (t - h) * 2 ^ (t - h))
      = ((1 + 4 * X : ℕ[X]) ^ G0).coeff h * ((1 + 2 * X : ℕ[X]) ^ (g0 - G0)).coeff (t - h) := by
        rw [coeff_four_pow, coeff_two_pow]
    _ ≤ ∑ x ∈ Finset.antidiagonal t, ((1 + 4 * X : ℕ[X]) ^ G0).coeff x.1 *
          ((1 + 2 * X : ℕ[X]) ^ (g0 - G0)).coeff x.2 :=
        Finset.single_le_sum (f := fun x : ℕ × ℕ => ((1 + 4 * X : ℕ[X]) ^ G0).coeff x.1 *
          ((1 + 2 * X : ℕ[X]) ^ (g0 - G0)).coeff x.2) (fun _ _ => Nat.zero_le _) hm

theorem feed_le (W : Occupancy) (q a b l i g F G n t h : ℕ)
    (ha : 1 ≤ a) (hb : b ≤ 4 * a) (hn : n ≤ l) (ht : t ≤ n) (hh : h ≤ t) (hGg : G ≤ g)
    (hval : l - n + i + (g + t) ≤ q)
    (hfit : ¬ 1 < G + h → foldAge W q a b 1 (l - n) i (g + t) F (G + h) < large) :
    Intake.feed (Flow.sample W q a b) l i g F G n t h ≤
      wsum W q (l - n) i (g + t) F (G + h) * ((q - (l - n + i)).choose n * 4 ^ n) +
      comb (G + h) h * 4 ^ h * (comb (g + t - (G + h)) (t - h) * 2 ^ (t - h)) := by
  unfold Intake.feed
  by_cases hc : 1 < G + h
  · rw [if_pos hc]
    exact Nat.zero_le _
  · rw [if_neg hc]
    have hfit' := hfit hc
    generalize hM : comb (G + h) h * 4 ^ h * (comb (g + t - (G + h)) (t - h) * 2 ^ (t - h)) = M
    have hG0 : G + h ≤ g + t := by omega
    have hs := sample_ceil_le W q a b (l - n) i (g + t) F (G + h) (n - t) ha hfit'
    have hfd := fold_dom W q a b (l - n) i (g + t) F (G + h) n hG0 hb hval
    have hM1 : M ≤ ((1 + 4 * X : ℕ[X]) ^ (G + h) * (1 + 2 * X) ^ (g + t - (G + h))).coeff t := by
      rw [← hM, comb_eq, comb_eq]
      exact feed_mult_le (G + h) (g + t) h t hh
    have hd : 0 < a ^ (q - (l - n + i + (g + t))) := pow_pos (by omega) _
    set P := foldPoly W q a b (l - n) i (g + t) F (G + h) with hP
    set F0 : ℕ[X] := (1 + 4 * X : ℕ[X]) ^ (G + h) * (1 + 2 * X) ^ (g + t - (G + h)) with hF0
    set d := a ^ (q - (l - n + i + (g + t))) with hdd
    have hM2 : M * P.coeff (n - t) ≤ (F0 * P).coeff n := by
      rw [coeff_mul]
      have hm : (t, n - t) ∈ Finset.antidiagonal n := by
        rw [Finset.mem_antidiagonal]; omega
      calc M * P.coeff (n - t) ≤ F0.coeff t * P.coeff (n - t) := Nat.mul_le_mul_right _ hM1
        _ ≤ ∑ x ∈ Finset.antidiagonal n, F0.coeff x.1 * P.coeff x.2 :=
          Finset.single_le_sum (f := fun x : ℕ × ℕ => F0.coeff x.1 * P.coeff x.2)
            (fun _ _ => Nat.zero_le _) hm
    have hlast : (F0 * P).coeff n ≤ d * (wsum W q (l - n) i (g + t) F (G + h) *
        ((q - (l - n + i)).choose n * 4 ^ n)) :=
      Nat.le_trans hfd (Nat.le_of_eq (by ring))
    calc M * Flow.sample W q a b (l - n) i (g + t) F (G + h) (n - t)
        ≤ M * (P.coeff (n - t) / d + 1) := Nat.mul_le_mul_left _ hs
      _ = M * (P.coeff (n - t) / d) + M := by ring
      _ ≤ M * P.coeff (n - t) / d + M :=
        Nat.add_le_add_right (Nat.mul_div_le_mul_div_assoc _ _ _) _
      _ ≤ (F0 * P).coeff n / d + M :=
        Nat.add_le_add_right (Nat.div_le_div_right hM2) _
      _ ≤ wsum W q (l - n) i (g + t) F (G + h) * ((q - (l - n + i)).choose n * 4 ^ n) + M :=
        Nat.add_le_add_right (Nat.div_le_of_le_mul hlast) _
end
end WarmCore.Intake.Light
