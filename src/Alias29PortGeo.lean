import Alias29PortCostRoot
open Finset BigOperators

namespace ShrincsGolfCandidate.Match

open Shp

/-! ### Number of tries -/

/-- Mean of `F` over `min (Geom x) C`. -/
noncomputable def geo (x : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, F => F 0
  | C + 1, F => x * F 1 + (1 - x) * geo x C fun m => F (m + 1)

theorem geo_mono {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∀ (C : ℕ) {F G : ℕ → ℝ}, (∀ m ≤ C, F m ≤ G m) → geo x C F ≤ geo x C G
  | 0, _, _, h => h 0 le_rfl
  | C + 1, _, _, h => add_le_add (mul_le_mul_of_nonneg_left (h 1 (by omega)) h0)
      (mul_le_mul_of_nonneg_left (geo_mono h0 h1 C fun m hm => h (m + 1) (by omega)) (by linarith))

theorem geo_lin {ι : Type*} (x a : ℝ) (S : Finset ι) (d : ι → ℝ) : ∀ (C : ℕ) (p : ι → ℕ → ℝ),
    geo x C (fun m => a + ∑ s ∈ S, p s m * d s) = a + ∑ s ∈ S, geo x C (p s) * d s
  | 0, _ => rfl
  | C + 1, p => by
    simp only [geo]
    rw [geo_lin x a S d C fun s m => p s (m + 1)]
    simp only [add_mul, sum_add_distrib, mul_add, mul_sum, mul_assoc]
    ring

theorem geo_ex {Ω : Type*} [Fintype Ω] (x : ℝ) : ∀ (C : ℕ) (F : Ω → ℕ → ℝ), 𝔼 o, geo x C (F o) = geo x C fun m => 𝔼 o, F o m
  | 0, _ => rfl
  | C + 1, F => by
    simp only [geo]
    rw [expect_add_distrib, ← mul_expect, ← mul_expect, geo_ex x C fun o m => F o (m + 1)]

theorem geo_smul (x c : ℝ) : ∀ (C : ℕ) (F : ℕ → ℝ), geo x C (fun m => c * F m) = c * geo x C F
  | 0, _ => rfl
  | C + 1, F => by simp only [geo]; rw [geo_smul x c C fun m => F (m + 1)]; ring

theorem geo_zero (x : ℝ) : ∀ C : ℕ, geo x C (fun _ => 0) = 0
  | 0 => rfl
  | C + 1 => by simp [geo, geo_zero x C]

/-- **The tilt**: the weight `z ^ m` is the factor `x z / y` and a smaller success chance `y`. Equality but for the last term. -/
theorem geo_tilt {x z y : ℝ} (hx : x ≤ 1) (hz : 1 ≤ z) (hy : y = 1 - (1 - x) * z) (y0 : 0 < y) : ∀ (C : ℕ) (F : ℕ → ℝ), (∀ m, 0 ≤ F m) →
    geo x C (fun m => z ^ m * F m) ≤ x * z / y * geo y C F
  | 0, F, h => by
    have : 1 ≤ x * z / y := by rw [le_div_iff₀ y0]; nlinarith
    simpa [geo] using le_mul_of_one_le_left (h 0) this
  | C + 1, F, h => by
    have ih := geo_tilt hx hz hy y0 C (fun m => F (m + 1)) fun m => h _
    have e : (fun m => z ^ (m + 1) * F (m + 1)) = fun m => z * (z ^ m * F (m + 1)) := funext fun m => by ring
    simp only [geo]
    rw [e, geo_smul]
    have e2 : (1 - x) * z = 1 - y := by linarith
    have e3 : x * z / y * (y * F 1) = x * z * F 1 := by field_simp
    have h1 : 0 ≤ (1 - x) * z := mul_nonneg (by linarith) (by linarith)
    calc x * (z ^ 1 * F 1) + (1 - x) * (z * geo x C fun m => z ^ m * F (m + 1))
        = x * z * F 1 + (1 - x) * z * geo x C fun m => z ^ m * F (m + 1) := by ring
      _ ≤ x * z * F 1 + (1 - x) * z * (x * z / y * geo y C fun m => F (m + 1)) := by gcongr
      _ = _ := by rw [mul_add, e3, e2]; ring

/-- Two costs that both grow with the number of tries: the moment of the sum is at least the product of the moments. -/
theorem geo_assoc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∀ (C : ℕ) {F G : ℕ → ℝ}, Monotone F → Monotone G →
    geo x C F * geo x C G ≤ geo x C fun m => F m * G m
  | 0, _, _, _, _ => le_rfl
  | 1, F, G, _, _ => by simp only [geo]; nlinarith
  | C + 2, F, G, hF, hG => by
    have low : ∀ (C : ℕ) (a : ℝ) (H : ℕ → ℝ), (∀ m, a ≤ H m) → a ≤ geo x C H := fun C => by
      induction C with
      | zero => exact fun a H h => h 0
      | succ C ih => intro a H h; simp only [geo]; nlinarith [h 1, ih a (fun m => H (m + 1)) fun m => h _]
    have ih := geo_assoc h0 h1 (C + 1) (F := fun m => F (m + 1)) (G := fun m => G (m + 1)) (fun a b h => hF (by omega)) fun a b h => hG (by omega)
    have f := low (C + 1) (F 1) (fun m => F (m + 1)) fun m => hF (by omega)
    have g := low (C + 1) (G 1) (fun m => G (m + 1)) fun m => hG (by omega)
    change (x * F 1 + (1 - x) * geo x (C + 1) fun m => F (m + 1)) * (x * G 1 + (1 - x) * geo x (C + 1) fun m => G (m + 1)) ≤
      x * (F 1 * G 1) + (1 - x) * geo x (C + 1) fun m => F (m + 1) * G (m + 1)
    generalize geo x (C + 1) (fun m => F (m + 1)) = a at *
    generalize geo x (C + 1) (fun m => G (m + 1)) = b at *
    have := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - x)
    have := mul_nonneg (mul_nonneg h0 (by linarith : 0 ≤ 1 - x)) (mul_nonneg (sub_nonneg.2 f) (sub_nonneg.2 g))
    nlinarith

/-- **The plain list cost is not enough**, even with the moment `x z / y` of an endless search for the message calls. -/
theorem plain_false : ∃ (x z y : ℝ) (C : ℕ) (F : ℕ → ℝ), 0 < x ∧ x ≤ 1 ∧ 1 ≤ z ∧ y = 1 - (1 - x) * z ∧ 0 < y ∧ Monotone F ∧ (∀ m, 0 ≤ F m) ∧
    x * z / y * geo x C F < geo x C fun m => z ^ m * F m :=
  ⟨1 / 2, 3 / 2, 1 / 4, 6, fun m => m, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun _ _ h => Nat.cast_le.2 h, fun m => Nat.cast_nonneg m, by norm_num [geo]⟩

/-- Pairs used until the first accepted answer. -/
def tries {ι V : Type*} (A : V → Bool) (f : ι → V) : List ι → ℕ
  | [] => 0
  | i :: I => if A (f i) then 1 else tries A f I + 1

theorem tries_congr {ι V : Type*} (A : V → Bool) {f g : ι → V} : ∀ {I : List ι}, (∀ i ∈ I, f i = g i) → tries A f I = tries A g I
  | [], _ => rfl
  | i :: I, h => by rw [tries, tries, h i (by simp), tries_congr A fun j hj => h j (by simp [hj])]

theorem tries_le {ι V : Type*} (A : V → Bool) (f : ι → V) : ∀ I : List ι, tries A f I ≤ I.length
  | [] => le_rfl
  | i :: I => by have := tries_le A f I; rw [tries, List.length_cons]; split_ifs <;> omega

section
variable {V ι : Type} [Fintype V] [Nonempty V] [Fintype ι] [DecidableEq ι]

/-- One coordinate is independent of the others. -/
theorem ex_coord (i : ι) (φ : V → ℝ) (H : (ι → V) → ℝ) (hH : ∀ f v, H (Function.update f i v) = H f) : 𝔼 f, φ (f i) * H f = (𝔼 v, φ v) * 𝔼 f, H f := by
  obtain ⟨v0⟩ := ‹Nonempty V›
  set e := (Equiv.funSplitAt i V).symm
  have e1 : ∀ p, e p i = p.1 := fun p => by simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
  have e2 : ∀ p, H (e p) = H (e (v0, p.2)) := fun p => by
    rw [← hH (e p) v0]
    congr 1
    funext j
    by_cases h : j = i
    · subst h; simp [e1]
    · simp [e, Equiv.funSplitAt, Equiv.piSplitAt, h]
  rw [← ex_equiv e, ← ex_equiv e H, ex_prod, ex_prod]
  simp only [e1]
  have : ∀ v, 𝔼 g, H (e (v, g)) = 𝔼 g, H (e (v0, g)) := fun v => expect_congr rfl fun g _ => e2 (v, g)
  simp only [this, ← mul_expect, ← expect_mul, Fintype.expect_const]

/-- **The tries of a search** over different inputs. -/
theorem ex_tries (A : V → Bool) {x : ℝ} (hx : (𝔼 v, if A v then (1 : ℝ) else 0) = x) : ∀ (I : List ι), I.Nodup → ∀ F : ℕ → ℝ, 𝔼 f : ι → V, F (tries A f I) = geo x I.length F
  | [], _, F => by simp only [tries, geo, List.length_nil, Fintype.expect_const]
  | i :: I, h, F => by
    obtain ⟨hi, hI⟩ := List.nodup_cons.1 h
    have hc : ∀ f v, F (tries A (Function.update f i v) I + 1) = F (tries A f I + 1) := fun f v => by
      rw [tries_congr A (f := Function.update f i v) (g := f) fun j hj => Function.update_of_ne (fun e : j = i => hi (e ▸ hj)) v f]
    have e : ∀ f : ι → V, F (tries A f (i :: I)) = (if A (f i) then (1 : ℝ) else 0) * F 1 + (1 - if A (f i) then (1 : ℝ) else 0) * F (tries A f I + 1) := fun f => by
      rw [tries]; split_ifs <;> simp
    rw [expect_congr rfl fun f _ => e f, expect_add_distrib, ex_coord i (fun v => if A v then (1 : ℝ) else 0) (fun _ => F 1) fun _ _ => rfl,
      ex_coord i (fun v => 1 - if A v then (1 : ℝ) else 0) _ hc, expect_sub_distrib, hx, Fintype.expect_const, Fintype.expect_const, ex_tries A hx I hI fun m => F (m + 1)]
    rfl
end

/-! ### One tree -/

section
variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] (π : V → N) (res : ∀ b, N → Fin (2 ^ b)) (A : V → Bool)

/-- Message calls and list calls of the search on a good tree. -/
def lzyU (s : Shp) (p : Orc N V s × (Inp N s → V)) : ℕ := tries A p.2 (lst π res s p.1) + lzy π res s (tries A p.2 (lst π res s p.1)) p.1

open Classical in
/-- Moment of `lzyU` on good trees. -/
noncomputable def MoU (z : ℝ) (s : Shp) : ℝ := 𝔼 p : Orc N V s × (Inp N s → V), if Goodn π res s p.1 then z ^ lzyU π res A s p else 0

/-- **Exact moment.** -/
theorem MoU_eq [Nonempty V] {x : ℝ} (hx : (𝔼 v, if A v then (1 : ℝ) else 0) = x) (z : ℝ) (s : Shp) :
    MoU π res A z s = geo x s.cap fun m => z ^ m * Mo π res z s m := by
  classical
  have e : ∀ o : Orc N V s, (𝔼 f : Inp N s → V, if Goodn π res s o then z ^ lzyU π res A s (o, f) else 0) =
      geo x s.cap fun m => z ^ m * if Goodn π res s o then z ^ lzy π res s m o else 0 := fun o => by
    by_cases h : Goodn π res s o
    · simp only [h, if_true, lzyU]
      rw [ex_tries A hx _ h.nodup fun m => z ^ (m + lzy π res s m o), h.len]
      simp only [pow_add]
    · simp only [h, if_false, mul_zero, geo_zero, Fintype.expect_const]
  rw [MoU, ex_prod, expect_congr rfl fun o _ => e o, geo_ex]
  simp only [← mul_expect, Mo]

/-- Mean of `(1 - y) ^ (equal pairs)`: no pair of two lists of `n` and `m` uniform residues is accepted. -/
noncomputable def sv (R : Type*) [Fintype R] [DecidableEq R] (y : ℝ) (n m : ℕ) : ℝ := 𝔼 p : (Fin n → R) × (Fin m → R), (1 - y) ^ cnt p.1 p.2

theorem geo_ind {y : ℝ} (h1 : y ≤ 1) : ∀ C k : ℕ, geo y C (fun T => if k < T then 1 else 0) ≤ (1 - y) ^ k
  | 0, k => by simpa [geo] using pow_nonneg (by linarith) k
  | C + 1, 0 => by
    have : ∀ C, geo y C (fun _ => 1) = 1 := fun C => by
      induction C with
      | zero => rfl
      | succ C ih => simp only [geo, ih]; ring
    simp [geo, this]
  | C + 1, k + 1 => by
    have := mul_le_mul_of_nonneg_left (geo_ind h1 C k) (by linarith : 0 ≤ 1 - y)
    simpa [geo, pow_succ'] using this

theorem geo_pT {R : Type*} [Fintype R] [DecidableEq R] {y : ℝ} (h1 : y ≤ 1) (n m C : ℕ) : geo y C (pT R n m) ≤ sv R y n m := by
  classical
  have e : geo y C (pT R n m) = 𝔼 p : (Fin n → R) × (Fin m → R), geo y C fun T => if cnt p.1 p.2 < T then 1 else 0 := by
    rw [geo_ex]; congr 1; funext T; exact expect_congr rfl fun p _ => by congr
  rw [e]
  exact ex_le_ex fun p => geo_ind h1 C _

/-- **Closed formula for `sv`**: with `r` residues, `exp (- y n m / r)` times a factor close to 1. -/
theorem sv_le {R : Type} [Fintype R] [DecidableEq R] [Nonempty R] {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (n m : ℕ) (hm : 0 < m) {r : ℝ} (hr : r = Fintype.card R) :
    sv R y n m ≤ Real.exp (-(y * n * m / r)) * (1 + (Real.exp (y ^ 2 * n / (2 * r) * m ^ 2) - 1) / m ^ 2 * (m + m * (m - 1) / r)) := by
  classical
  have r0 : 0 < r := by rw [hr]; exact_mod_cast Fintype.card_pos
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  set lam := y ^ 2 * n / (2 * r)
  have lam0 : 0 ≤ lam := by positivity
  let d : (Fin m → R) → R → ℕ := fun g a => #{j | g j = a}
  let S : (Fin m → R) → ℝ := fun g => ∑ a, (d g a : ℝ) ^ 2
  have d1 : ∀ g, ∑ a, (d g a : ℝ) = m := fun g => by
    have := card_eq_sum_card_fiberwise (f := g) (s := univ) (t := univ) fun _ _ => mem_univ _
    rw [card_univ, Fintype.card_fin] at this
    exact_mod_cast this.symm
  have S0 : ∀ g, 0 ≤ S g := fun g => sum_nonneg fun _ _ => by positivity
  have S1 : ∀ g, S g ≤ m ^ 2 := fun g => by
    rw [← d1 g]; exact sum_sq_le_sq_sum_of_nonneg fun _ _ => Nat.cast_nonneg _
  -- the left list, for a fixed right list
  have left : ∀ g : Fin m → R, 𝔼 f : Fin n → R, (1 - y) ^ cnt f g ≤ Real.exp (-(y * n * m / r)) * Real.exp (lam * S g) := fun g => by
    have e1 : ∀ f : Fin n → R, (1 - y) ^ cnt f g = ∏ i, (1 - y) ^ d g (f i) := fun f => by
      rw [prod_pow_eq_pow_sum]
      congr 1
      rw [cnt, card_filter, ← univ_product_univ, sum_product]
      exact sum_congr rfl fun i _ => by
        change _ = #{j | g j = f i}
        rw [card_filter]; exact sum_congr rfl fun j _ => by simp only [eq_comm]
    have e2 : 𝔼 f : Fin n → R, (1 - y) ^ cnt f g = (𝔼 a, (1 - y) ^ d g a) ^ n := by
      rw [expect_congr rfl fun f _ => e1 f, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow, Fintype.sum_pow]
      simp
    have e3 : 𝔼 a, (1 - y) ^ d g a ≤ Real.exp (-(y * m / r) + y ^ 2 * S g / (2 * r)) := by
      refine (ex_le_ex fun a => Alias29.SearchCost.bonf y h0 h1 (d g a)).trans (le_trans (le_of_eq ?_) (Real.add_one_le_exp _))
      rw [Fintype.expect_eq_sum_div_card, ← hr, sum_add_distrib, sum_sub_distrib, ← sum_mul, d1, ← sum_div, ← sum_mul]
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, ← hr]
      field_simp
      ring
    rw [e2, ← Real.exp_add]
    refine (pow_le_pow_left₀ (expect_nonneg fun a _ => pow_nonneg (by linarith) _) e3 n).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [lam]
    ring
  -- the exponential lies below its chord
  have chord : ∀ g, Real.exp (lam * S g) ≤ 1 + (Real.exp (lam * m ^ 2) - 1) / m ^ 2 * S g := fun g => by
    have t0 : 0 ≤ S g / m ^ 2 := div_nonneg (S0 g) (by positivity)
    have t1 : S g / m ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (S1 g)
    have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (lam * m ^ 2)) (sub_nonneg.2 t1) t0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
    rw [show S g / m ^ 2 * (lam * m ^ 2) = lam * S g by field_simp] at this
    refine this.trans (le_of_eq ?_)
    ring
  have mean : 𝔼 g, S g = m + m * (m - 1) / r := by
    have a1 : ∀ g, S g = ∑ i : Fin m, ∑ j : Fin m, if g i = g j then (1 : ℝ) else 0 := fun g => by
      have : ∀ a, (d g a : ℝ) ^ 2 = ∑ i : Fin m, ∑ j : Fin m, if g i = a ∧ g j = a then (1 : ℝ) else 0 := fun a => by
        simp only [d, card_filter]
        push_cast
        rw [sq, sum_mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs <;> simp_all
      simp only [S, this]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_eq_single (g i)]
      · simp only [true_and, eq_comm]
      · intro a _ ha; rw [if_neg fun h => ha h.1.symm]
      · simp
    have a2 : ∀ i j : Fin m, (𝔼 g : Fin m → R, if g i = g j then (1 : ℝ) else 0) = if i = j then 1 else 1 / r := fun i j => by
      by_cases h : i = j
      · simp [h]
      rw [if_neg h]
      have he : Function.Injective ![i, j] := by
        intro a b; fin_cases a <;> fin_cases b <;> simp [h, Ne.symm h]
      refine Eq.trans (expect_congr rfl fun g _ => ?_) ((ex_pull (V := R) (R := R) id (fun a => by simp [filter_eq']) ![i, j] he fun f => if f 0 = f 1 then (1 : ℝ) else 0).trans ?_)
      · rfl
      rw [← ex_equiv (finTwoArrowEquiv R).symm, ex_prod]
      have : ∀ a : R, (𝔼 b : R, if (finTwoArrowEquiv R).symm (a, b) 0 = (finTwoArrowEquiv R).symm (a, b) 1 then (1 : ℝ) else 0) = 1 / r := fun a => by
        simp [finTwoArrowEquiv, Fintype.expect_eq_sum_div_card, hr]
      simp only [this, Fintype.expect_const]
    simp only [a1]
    rw [expect_sum_comm]
    simp only [expect_sum_comm, a2]
    have : ∀ i : Fin m, (∑ j : Fin m, if i = j then (1 : ℝ) else 1 / r) = 1 + (m - 1) / r := fun i => by
      rw [← add_sum_erase _ _ (mem_univ i), if_pos rfl, sum_congr rfl fun j hj => if_neg (ne_of_mem_erase hj).symm, sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub hm]
      push_cast; ring
    simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have c0 : 0 ≤ (Real.exp (lam * m ^ 2) - 1) / m ^ 2 := div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) (by positivity)
  rw [sv, ex_prod, expect_comm]
  refine (ex_le_ex fun g => (left g).trans (mul_le_mul_of_nonneg_left (chord g) (Real.exp_pos _).le)).trans (le_of_eq ?_)
  rw [← mul_expect, expect_add_distrib, ← mul_expect, mean, Fintype.expect_const]

/-- **Cost of one tree**: the message calls alone, times the lists for the success chance `y`. `Al`, `Ar` bound the moments of the two halves, `q s` the chance of
no accepted pair after `s` half-steps. -/
theorem MoU_le [Nonempty V] {x z y : ℝ} (hx : (𝔼 v, if A v then (1 : ℝ) else 0) = x) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hz : 1 ≤ z) (hy : y = 1 - (1 - x) * z) (y0 : 0 < y) (b C : ℕ) (l r : Shp)
    (hb : Bal fun v => res b (π v)) (hc : l.cap = r.cap) (Al Ar : ℕ → ℝ) (hA : ∀ j ≤ l.cap, Mo π res z l j ≤ Al j) (hB : ∀ j ≤ l.cap, Mo π res z r j ≤ Ar j) (q : ℕ → ℝ)
    (hq : ∀ s < l.cap + l.cap, sv (Fin (2 ^ b)) y ((s + 1) / 2) (s / 2) ≤ q s)
    (hG : ∀ s < l.cap + l.cap, z ^ s * (Al ((s + 1) / 2) * Ar (s / 2)) ≤ z ^ (s + 1) * (Al ((s + 1 + 1) / 2) * Ar ((s + 1) / 2))) :
    MoU π res A z (join b C l r) ≤ x * z / y * (Al 0 * Ar 0 + ∑ s ∈ range (l.cap + l.cap), q s *
      (z ^ (s + 1) * (Al ((s + 1 + 1) / 2) * Ar ((s + 1) / 2)) - z ^ s * (Al ((s + 1) / 2) * Ar (s / 2)))) := by
  classical
  have y1 : y ≤ 1 := by rw [hy]; nlinarith
  rw [MoU_eq π res A hx]
  refine (geo_tilt hx1 hz hy y0 _ _ fun m => expect_nonneg fun o _ => by split_ifs <;> positivity).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (geo_mono y0.le y1 _ fun m _ => Mo_join π res z hz b C m l r hb hc Al Ar hA hB (fun s => pT (Fin (2 ^ b)) ((s + 1) / 2) (s / 2) m) (fun _ _ => le_rfl) hG).trans ?_
  rw [geo_lin y _ _ _ _ fun s m => pT (Fin (2 ^ b)) ((s + 1) / 2) (s / 2) m]
  refine add_le_add_right (sum_le_sum fun s hs => mul_le_mul_of_nonneg_right ((geo_pT y1 _ _ _).trans (hq s (mem_range.1 hs))) (sub_nonneg.2 (hG s (mem_range.1 hs)))) _
end

end ShrincsGolfCandidate.Match
