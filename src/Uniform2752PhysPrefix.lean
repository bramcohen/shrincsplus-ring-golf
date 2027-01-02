import Uniform2752PhysPlan
import Uniform2752PhysRedesign

/-!
The two-prefix stage prices at owner and HT0 (`docs/reduction/FSOwnerRedesign2752.md` "Two nested
prefixes", `docs/reduction/FSOwnerPrefix2752.md`), reduced to model facts of the search.

* `powUp`, `pow_le_powUp`: upward power certificates by rounded repeated squaring.
* `B_cert`, `F_cert` (kernel): with `L = 39/2^36 + 2^−79` (owner) or `2^−33 + 2^−85` (HT0),
  `h = 128070·NS/2^144`, `q = Q/10^7`, `O` the old offer limits 722181/898520 and
  `N = 1150000/1100000`:
  `L + (1−h)^O + q^14 ≤ B` and `L + (1−h)^N + (1−h)^O/8192 + q^14 ≤ F` for `physRedesign`.
* `two_prefix`: if the enlarged search agrees with the old one on the old good prefix, its debit is
  at most `D`, the old success price is `S`, `Pr(old defect) ≤ B` and `Pr(miss) ≤ F`, then
  `𝔼 R^d (ok ? x : u) ≤ (S + D B) x + D F u`.
* `miss_bound`: over lists × draws, with shortage `pr bad ≤ L`, joins `pr G ≤ g`, at least `O` draw
  cells off `bad` and `N` off `bad ∪ G`, per-list no-issue `≤ c^n`, refusals `≤ q`:
  `Pr(miss) ≤ L + c^N + g c^O + q`.
* `prefix_stage`: the two together with the certificates.
* `owner_stage`, `ht0_stage`: the stage prices of `physRedesign` at owner `(z_w α, z_w β)` and
  HT0 `(a₁, f₁)`, i.e. the `s0` and `s1` fields of `Visit4.Priced (freshA physRedesign w) …`.
-/
set_option autoImplicit false

namespace Uniform2752.PhysPrefix
open Uniform2754.Calls (R rate_one Width)
open Uniform2752.PhysSheet (Phys pw pow_le_pw row_bound)
open Uniform2752.PhysRedesign (physRedesign physRedesign_valid)
open Uniform2752.PhysPlan (freshA freshF)
open Finset BigOperators ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

/-! ### Upward power certificates -/

def rnd (s : ℕ) (x : ℚ) : ℚ := (⌈x * 2^s⌉ : ℚ) / 2^s

theorem le_rnd (s : ℕ) (x : ℚ) : x ≤ rnd s x := by
  unfold rnd
  rw [le_div_iff₀ (by positivity)]
  exact Int.le_ceil _

/-- `y · b^k`, rounded up at scale `2^s` after every product (fuel `f`). -/
def powUp (s : ℕ) : ℕ → ℚ → ℚ → ℕ → ℚ
  | 0, y, _, _ => y
  | f+1, y, b, k => if k = 0 then y else
      powUp s f (if k % 2 = 1 then rnd s (y*b) else y) (rnd s (b*b)) (k/2)

theorem powUp_ge (s : ℕ) : ∀ (f : ℕ) {Y y B b : ℚ} {k : ℕ}, 0 ≤ Y → Y ≤ y → 0 ≤ B → B ≤ b →
    k < 2^f → Y * B^k ≤ powUp s f y b k
  | 0, Y, y, B, b, k, hY, hy, hB, hb, hk => by
    have k0 : k = 0 := by simpa using hk
    subst k0
    simpa [powUp] using hy
  | f+1, Y, y, B, b, k, hY, hy, hB, hb, hk => by
    by_cases k0 : k = 0
    · subst k0
      simpa [powUp] using hy
    simp only [powUp, if_neg k0]
    have hk2 : k / 2 < 2^f := by rw [pow_succ] at hk; omega
    have e : k = k % 2 + 2 * (k / 2) := by omega
    have split : Y * B^k = (Y * B^(k%2)) * (B*B)^(k/2) := by
      calc Y * B^k = Y * B^(k%2 + 2*(k/2)) := by rw [← e]
        _ = (Y * B^(k%2)) * (B*B)^(k/2) := by rw [pow_add, pow_mul, sq, mul_assoc]
    rw [split]
    have hbb : B * B ≤ rnd s (b*b) := (mul_le_mul hb hb hB (hB.trans hb)).trans (le_rnd _ _)
    refine powUp_ge s f (mul_nonneg hY (pow_nonneg hB _)) ?_ (mul_nonneg hB hB) hbb hk2
    by_cases odd : k % 2 = 1
    · rw [if_pos odd, odd, pow_one]
      exact (mul_le_mul hy hb hB (hY.trans hy)).trans (le_rnd _ _)
    · have z : k % 2 = 0 := by omega
      rw [if_neg odd, z, pow_zero, mul_one]
      exact hy

theorem pow_le_powUp (s f : ℕ) {b : ℚ} (hb : 0 ≤ b) {k : ℕ} (hk : k < 2^f) :
    b^k ≤ powUp s f 1 b k := by
  simpa using powUp_ge s f zero_le_one le_rfl hb le_rfl hk

/-! ### The constants and their certificates -/

/-- Old shortages plus enlarged repeats. -/
def L : ℕ → ℚ
  | 0 => 39/2^36 + 1/2^79
  | _ => 1/2^33 + 1/2^85

/-- The per-offer issue probability `h = 128070·NS/2^144`. -/
def hrate (i : ℕ) : ℚ := 128070 * (Uniform2752.Bridge.strict.NS i : ℚ) / 2^144

/-- The refusal parameter `q = Q/10^7`. -/
def qr (i : ℕ) : ℚ := (Uniform2752.Bridge.strict.Q i : ℚ) / 10^7

/-- The enlarged and the old offer limits. -/
def Nnew : ℕ → ℕ
  | 0 => 1150000
  | _ => 1100000
def Oold (i : ℕ) : ℕ := Uniform2752.Bridge.strict.O i

theorem miss_range : ∀ i < 2, 0 ≤ 1 - hrate i ∧ 1 - hrate i ≤ 1 := by decide +kernel

theorem B_cert : ∀ i < 2,
    L i + powUp 256 21 1 (1 - hrate i) (Oold i) + qr i ^ 14 ≤ physRedesign.B i := by
  decide +kernel

theorem F_cert : ∀ i < 2,
    L i + powUp 256 21 1 (1 - hrate i) (Nnew i) + 1/8192 * powUp 256 21 1 (1 - hrate i) (Oold i) +
      qr i ^ 14 ≤ physRedesign.F i := by
  decide +kernel

theorem limits : ∀ i < 2, Oold i < 2^21 ∧ Nnew i < 2^21 := by decide +kernel

theorem B_bound {i : ℕ} (hi : i < 2) :
    (L i : ℝ) + ((1 - hrate i : ℚ) : ℝ) ^ (Oold i) + (qr i : ℝ) ^ 14 ≤ (physRedesign.B i : ℝ) := by
  have p := pow_le_powUp 256 21 (miss_range i hi).1 (limits i hi).1
  have c := B_cert i hi
  exact_mod_cast (by linarith : L i + (1 - hrate i) ^ (Oold i) + qr i ^ 14 ≤ physRedesign.B i)

theorem F_bound {i : ℕ} (hi : i < 2) :
    (L i : ℝ) + (((1 - hrate i : ℚ) : ℝ) ^ (Nnew i) + 1/8192 * ((1 - hrate i : ℚ) : ℝ) ^ (Oold i)) +
      (qr i : ℝ) ^ 14 ≤ (physRedesign.F i : ℝ) := by
  have p := pow_le_powUp 256 21 (miss_range i hi).1 (limits i hi).2
  have p' := pow_le_powUp 256 21 (miss_range i hi).1 (limits i hi).1
  have c := F_cert i hi
  have q : L i + ((1 - hrate i) ^ (Nnew i) + 1/8192 * (1 - hrate i) ^ (Oold i)) + qr i ^ 14 ≤
      physRedesign.F i := by linarith
  have := (Rat.cast_le (K := ℝ)).mpr q
  push_cast at this ⊢
  exact this

/-! ### The two prefixes -/

/-- **The two-prefix stage price.** -/
theorem two_prefix {Ω : Type} [Fintype Ω] (d d' : Ω → ℕ) (ok ok' : Ω → Bool) {S D Bm Fm X u : ℝ}
    (same : ∀ b, ok' b = true → d b = d' b ∧ ok b = true)
    (hard : ∀ b, R ^ d b ≤ D)
    (old : (𝔼 b, if ok' b then R ^ d' b else 0) ≤ S)
    (hB : pr (fun b => ok' b = false) ≤ Bm) (hF : pr (fun b => ok b = false) ≤ Fm)
    (hD : 0 ≤ D) (hX : 0 ≤ X) (hu : 0 ≤ u) :
    (𝔼 b, R ^ d b * (if ok b then X else u)) ≤ (S + D * Bm) * X + (D * Fm) * u := by
  have point : ∀ b, R ^ d b * (if ok b then X else u) ≤
      (if ok' b then R ^ d' b else 0) * X + ((if ok' b = false then 1 else 0) * D) * X +
        ((if ok b = false then 1 else 0) * D) * u := by
    intro b
    have hd := hard b
    have r : 0 ≤ R ^ d b := pow_nonneg (zero_le_one.trans rate_one) _
    have s1 := mul_le_mul_of_nonneg_right hd hX
    have s2 := mul_le_mul_of_nonneg_right hd hu
    have s3 := mul_nonneg hD hX
    have s4 := mul_nonneg r hu
    cases h' : ok' b with
    | true =>
      obtain ⟨e, o⟩ := same b h'
      rw [o, e]
      simp
    | false =>
      cases hb : ok b <;> simp <;> linarith
  have ind : ∀ k : Ω → Bool, (𝔼 b, if k b = false then (1:ℝ) else 0) = pr (fun b => k b = false) := by
    intro k
    unfold pr
    refine Finset.expect_congr rfl fun b _ => ?_
    split_ifs <;> rfl
  calc
    _ ≤ 𝔼 b, ((if ok' b then R ^ d' b else 0) * X + ((if ok' b = false then 1 else 0) * D) * X +
        ((if ok b = false then 1 else 0) * D) * u) := Finset.expect_le_expect fun b _ => point b
    _ = (𝔼 b, if ok' b then R ^ d' b else 0) * X + (pr (fun b => ok' b = false) * D) * X +
        (pr (fun b => ok b = false) * D) * u := by
      simp only [expect_add_distrib, ← expect_mul]
      rw [ind ok', ind ok]
    _ ≤ S * X + (Bm * D) * X + (Fm * D) * u := by
      gcongr
    _ = _ := by ring

theorem pr_prod {Λ Δ : Type} [Fintype Λ] [Fintype Δ] (P : Λ × Δ → Prop) :
    pr P = 𝔼 ℓ, pr (fun δ => P (ℓ, δ)) := by
  unfold pr
  exact ex_prod _

theorem pr_const {Δ : Type} [Fintype Δ] [Nonempty Δ] (Q : Prop) :
    pr (fun _ : Δ => Q) = if Q then 1 else 0 := by
  unfold pr
  exact Finset.expect_const Finset.univ_nonempty _

/-- **The failure decomposition** over lists `Λ` and draws `Δ`. -/
theorem miss_bound {Λ Δ : Type} [Fintype Λ] [Fintype Δ] [Nonempty Λ] [Nonempty Δ]
    (miss refuse : Λ × Δ → Prop)
    (bad G : Λ → Prop) (n : Λ → ℕ) {L g q c : ℝ} {O N : ℕ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hbad : pr bad ≤ L) (hG : pr G ≤ g)
    (hO : ∀ ℓ, ¬ bad ℓ → O ≤ n ℓ) (hN : ∀ ℓ, ¬ bad ℓ → ¬ G ℓ → N ≤ n ℓ)
    (hdraw : ∀ ℓ, ¬ bad ℓ → pr (fun δ => miss (ℓ, δ) ∧ ¬ refuse (ℓ, δ)) ≤ c ^ n ℓ)
    (hq : pr refuse ≤ q) :
    pr miss ≤ L + (c ^ N + g * c ^ O) + q := by
  have hcO : 0 ≤ c ^ O := pow_nonneg hc0 _
  have hcN : 0 ≤ c ^ N := pow_nonneg hc0 _
  have sub : pr miss ≤ pr (fun p : Λ × Δ => bad p.1) +
      pr (fun p : Λ × Δ => ¬ bad p.1 ∧ miss p ∧ ¬ refuse p) + pr refuse := by
    refine (pr_mono (Q := fun p => (bad p.1 ∨ (¬ bad p.1 ∧ miss p ∧ ¬ refuse p)) ∨ refuse p)
      fun p hp => ?_).trans ((pr_or _ _).trans (add_le_add (pr_or _ _) le_rfl))
    by_cases b : bad p.1
    · exact Or.inl (Or.inl b)
    · by_cases r : refuse p
      · exact Or.inr r
      · exact Or.inl (Or.inr ⟨b, hp, r⟩)
  have first : pr (fun p : Λ × Δ => bad p.1) = pr bad := by
    rw [pr_prod]
    simp only [pr_const]
    rfl
  have mid : pr (fun p : Λ × Δ => ¬ bad p.1 ∧ miss p ∧ ¬ refuse p) ≤ c ^ N + g * c ^ O := by
    rw [pr_prod]
    calc
      _ ≤ 𝔼 ℓ : Λ, (c ^ N + (if G ℓ then 1 else 0) * c ^ O) := by
        refine Finset.expect_le_expect fun ℓ _ => ?_
        have top : 0 ≤ c ^ N + (if G ℓ then (1:ℝ) else 0) * c ^ O := by
          split <;> nlinarith
        by_cases b : bad ℓ
        · have z : pr (fun δ : Δ => ¬ bad (ℓ, δ).1 ∧ miss (ℓ, δ) ∧ ¬ refuse (ℓ, δ)) = 0 := by
            rw [pr_congr (Q := fun _ => False) (fun δ => by simp [b]), pr_const]
            simp
          rw [z]
          exact top
        · have e : pr (fun δ : Δ => ¬ bad (ℓ, δ).1 ∧ miss (ℓ, δ) ∧ ¬ refuse (ℓ, δ)) =
              pr (fun δ => miss (ℓ, δ) ∧ ¬ refuse (ℓ, δ)) := pr_congr fun δ => by simp [b]
          rw [e]
          refine (hdraw ℓ b).trans ?_
          by_cases hg : G ℓ
          · simp only [hg, if_true, one_mul]
            exact (pow_le_pow_of_le_one hc0 hc1 (hO ℓ b)).trans (le_add_of_nonneg_left hcN)
          · simp only [hg, if_false, zero_mul, add_zero]
            exact pow_le_pow_of_le_one hc0 hc1 (hN ℓ b hg)
      _ = c ^ N + pr G * c ^ O := by
        rw [expect_add_distrib, Finset.expect_const Finset.univ_nonempty, ← expect_mul, pr]
      _ ≤ c ^ N + g * c ^ O := by gcongr
  rw [first] at sub
  linarith

/-- **A two-prefix stage of `physRedesign`** (`i = 0` owner, `i = 1` HT0), from the search model. -/
theorem prefix_stage {Λ Δ : Type} [Fintype Λ] [Fintype Δ] [Nonempty Λ] [Nonempty Δ] {i : ℕ} (hi : i < 2)
    (d d' : Λ × Δ → ℕ) (ok ok' : Λ × Δ → Bool) (bad G : Λ → Prop) (n n' : Λ → ℕ)
    (refuse : Λ × Δ → Prop) {S D X u : ℝ}
    (same : ∀ p, ok' p = true → d p = d' p ∧ ok p = true)
    (hard : ∀ p, R ^ d p ≤ D) (hD : 0 ≤ D)
    (old : (𝔼 p, if ok' p then R ^ d' p else 0) ≤ S)
    (hbad : pr bad ≤ (L i : ℝ)) (hG : pr G ≤ 1/8192)
    (hn : ∀ ℓ, ¬ bad ℓ → Oold i ≤ n ℓ) (hN : ∀ ℓ, ¬ bad ℓ → ¬ G ℓ → Nnew i ≤ n ℓ)
    (hn' : ∀ ℓ, ¬ bad ℓ → Oold i ≤ n' ℓ)
    (draw : ∀ ℓ, ¬ bad ℓ → pr (fun δ => ok (ℓ, δ) = false ∧ ¬ refuse (ℓ, δ)) ≤
      ((1 - hrate i : ℚ) : ℝ) ^ (n ℓ))
    (draw' : ∀ ℓ, ¬ bad ℓ → pr (fun δ => ok' (ℓ, δ) = false ∧ ¬ refuse (ℓ, δ)) ≤
      ((1 - hrate i : ℚ) : ℝ) ^ (n' ℓ))
    (hq : pr refuse ≤ (qr i : ℝ) ^ 14) (hX : 0 ≤ X) (hu : 0 ≤ u) :
    (𝔼 p, R ^ d p * (if ok p then X else u)) ≤
      (S + D * physRedesign.B i) * X + (D * physRedesign.F i) * u := by
  have c0 : (0 : ℝ) ≤ ((1 - hrate i : ℚ) : ℝ) := by exact_mod_cast (miss_range i hi).1
  have c1 : ((1 - hrate i : ℚ) : ℝ) ≤ 1 := by exact_mod_cast (miss_range i hi).2
  have mB := miss_bound (fun p => ok' p = false) refuse bad (fun _ => False) n' c0 c1 hbad
    (g := 0) (by simp [pr]) hn' (fun ℓ b _ => hn' ℓ b) draw' hq
  have mF := miss_bound (fun p => ok p = false) refuse bad G n c0 c1 hbad hG hn hN draw hq
  refine two_prefix d d' ok ok' same hard old ?_ ?_ hD hX hu
  · refine mB.trans ?_
    have := B_bound hi
    linarith
  · exact mF.trans (F_bound hi)

/-- **The owner stage price** of `physRedesign` at width `w` (the `s0` field). -/
theorem owner_stage {Λ Δ : Type} [Fintype Λ] [Fintype Δ] [Nonempty Λ] [Nonempty Δ] (w : Width)
    (d d' : Λ × Δ → ℕ) (ok ok' : Λ × Δ → Bool) (bad G : Λ → Prop) (n n' : Λ → ℕ)
    (refuse : Λ × Δ → Prop) {X u : ℝ}
    (same : ∀ p, ok' p = true → d p = d' p ∧ ok p = true)
    (debit : ∀ p, d p ≤ (physRedesign.S.ws.getD w.row (0,0,0,1,0)).1 + 1250000)
    (old : (𝔼 p, if ok' p then R ^ d' p else 0) ≤
      ((physRedesign.S.z w.row * physRedesign.S.Sr 0 : ℚ) : ℝ))
    (hbad : pr bad ≤ (L 0 : ℝ)) (hG : pr G ≤ 1/8192)
    (hn : ∀ ℓ, ¬ bad ℓ → Oold 0 ≤ n ℓ) (hN : ∀ ℓ, ¬ bad ℓ → ¬ G ℓ → Nnew 0 ≤ n ℓ)
    (hn' : ∀ ℓ, ¬ bad ℓ → Oold 0 ≤ n' ℓ)
    (draw : ∀ ℓ, ¬ bad ℓ → pr (fun δ => ok (ℓ, δ) = false ∧ ¬ refuse (ℓ, δ)) ≤
      ((1 - hrate 0 : ℚ) : ℝ) ^ (n ℓ))
    (draw' : ∀ ℓ, ¬ bad ℓ → pr (fun δ => ok' (ℓ, δ) = false ∧ ¬ refuse (ℓ, δ)) ≤
      ((1 - hrate 0 : ℚ) : ℝ) ^ (n' ℓ))
    (hq : pr refuse ≤ (qr 0 : ℝ) ^ 14) (hX : 0 ≤ X) (hu : 0 ≤ u) :
    (𝔼 p, R ^ d p * (if ok p then X else u)) ≤
      freshA physRedesign w 0 * X + freshF physRedesign w 0 * u := by
  have hP := physRedesign_valid
  have hw : w.row < 16 := by cases w <;> decide
  have r := zero_le_one.trans rate_one
  have hard : ∀ p, R ^ d p ≤ ((physRedesign.S.z w.row * pw physRedesign.own : ℚ) : ℝ) := by
    intro p
    refine (pow_le_pow_right₀ rate_one (debit p)).trans ?_
    rw [pow_add, Rat.cast_mul]
    exact mul_le_mul (row_bound hP.2.2.2.2.1 hP.2.2.2.2.2.1 _ hw)
      (pow_le_pw hP.2.2.2.2.2.2.2.2.1) (pow_nonneg r _)
      ((pow_nonneg r _).trans (row_bound hP.2.2.2.2.1 hP.2.2.2.2.2.1 _ hw))
  have hD : (0 : ℝ) ≤ ((physRedesign.S.z w.row * pw physRedesign.own : ℚ) : ℝ) := by
    exact_mod_cast mul_nonneg (Uniform2752.PhysSheet.z_nonneg _ _) (Uniform2752.PhysSheet.pw_nonneg _)
  refine (prefix_stage (by decide) d d' ok ok' bad G n n' refuse same hard hD old hbad hG hn hN hn'
    draw draw' hq hX hu).trans_eq ?_
  simp only [freshA, freshF, Phys.alpha, Phys.beta]
  push_cast
  ring

/-- **The HT0 stage price** of `physRedesign` (the `s1` field). -/
theorem ht0_stage {Λ Δ : Type} [Fintype Λ] [Fintype Δ] [Nonempty Λ] [Nonempty Δ] (w : Width)
    (d d' : Λ × Δ → ℕ) (ok ok' : Λ × Δ → Bool) (bad G : Λ → Prop) (n n' : Λ → ℕ)
    (refuse : Λ × Δ → Prop) {X u : ℝ}
    (same : ∀ p, ok' p = true → d p = d' p ∧ ok p = true)
    (debit : ∀ p, d p ≤ 1870411)
    (old : (𝔼 p, if ok' p then R ^ d' p else 0) ≤
      ((physRedesign.S.Sr 1 * physRedesign.S.zT 0 : ℚ) : ℝ))
    (hbad : pr bad ≤ (L 1 : ℝ)) (hG : pr G ≤ 1/8192)
    (hn : ∀ ℓ, ¬ bad ℓ → Oold 1 ≤ n ℓ) (hN : ∀ ℓ, ¬ bad ℓ → ¬ G ℓ → Nnew 1 ≤ n ℓ)
    (hn' : ∀ ℓ, ¬ bad ℓ → Oold 1 ≤ n' ℓ)
    (draw : ∀ ℓ, ¬ bad ℓ → pr (fun δ => ok (ℓ, δ) = false ∧ ¬ refuse (ℓ, δ)) ≤
      ((1 - hrate 1 : ℚ) : ℝ) ^ (n ℓ))
    (draw' : ∀ ℓ, ¬ bad ℓ → pr (fun δ => ok' (ℓ, δ) = false ∧ ¬ refuse (ℓ, δ)) ≤
      ((1 - hrate 1 : ℚ) : ℝ) ^ (n' ℓ))
    (hq : pr refuse ≤ (qr 1 : ℝ) ^ 14) (hX : 0 ≤ X) (hu : 0 ≤ u) :
    (𝔼 p, R ^ d p * (if ok p then X else u)) ≤
      freshA physRedesign w 1 * X + freshF physRedesign w 1 * u := by
  have hP := physRedesign_valid
  have hard : ∀ p, R ^ d p ≤ ((pw physRedesign.ht0 : ℚ) : ℝ) := fun p =>
    (pow_le_pow_right₀ rate_one (debit p)).trans (pow_le_pw hP.2.2.2.2.2.2.2.2.2.1)
  have hD : (0 : ℝ) ≤ ((pw physRedesign.ht0 : ℚ) : ℝ) := by
    exact_mod_cast Uniform2752.PhysSheet.pw_nonneg _
  refine (prefix_stage (by decide) d d' ok ok' bad G n n' refuse same hard hD old hbad hG hn hN hn'
    draw draw' hq hX hu).trans_eq ?_
  simp only [freshA, freshF, Phys.a, Phys.f]
  push_cast
  ring

end
end Uniform2752.PhysPrefix
