import Uniform2754HighSourceOrderedEventBulk
/-!
B2 and B4 of the bulk lemma (amine; statement from danieljperry-c1).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, abstract (Mathlib only through Bulk).

* `kmu_insert_not`, `kmu_insert_ins` : the kid measure when one site is added to `K` (not kept: factor `1 - p`; kept: factor `p`).
* `lemmaB2` : block `{c1, c2}` with `c1 < c2` in one block:
  `sum over Y subset {c1,c2} of kmu * inW = (1-p)^2 + p(1-p)(S c1 + S c2) + p^2 S c1 S c2 (1 + Psi c1 c2)`.
* B4, the chain block `0, 1, ..., n-1` (index `i` is the site `c_(i+1)`), only consecutive pairs carry `b`:
  `chW s b Y = prod over i in Y of (s i * (if i-1 in Y then 1 + b else 1))`, `chG n t = sum over Y subset range n of kmu * chW * (if n-1 in Y then t else 1)`.
  `chG_succ` : `chG (n+1) t = (1-p) chG n 1 + p s_n t chG n (1+b)` (the 2x2 transfer step: with `A n = chG n 1`, `C n = chG n (1+b)`,
  `A(n+1) = (1-p) A n + p s_n C n`, `C(n+1) = (1-p) A n + p s_n (1+b) C n`).
  `lemmaB4` : for `0 <= p < 1`, `0 <= s`, `0 <= b`: `chG n 1 = prod over i < n of chD i` (identity) with `chPi 0 = 0`,
  `chPi (i+1) = p s_i (1 + b chPi i) / (1 - p + p s_i (1 + b chPi i))`, `chD i = 1 - p + p s_i (1 + b chPi i)`, and `chG n (1+b) = chG n 1 * (1 + b chPi n)`.
  `chG_two` : the case `n = 2` agrees with `lemmaB2`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
noncomputable section

section Kmu
variable {α : Type} [LinearOrder α]

theorem kmu_insert_not (p : ℚ) {a : α} {K Y : Finset α} (ha : a ∉ K) (hY : Y ⊆ K) :
    kmu p (insert a K) Y = (1 - p) * kmu p K Y := by
  unfold kmu
  have h1 : insert a K \ Y = insert a (K \ Y) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨h | h, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, h2⟩
    · rintro (h | ⟨h, h2⟩)
      · exact ⟨Or.inl h, by rw [h]; exact fun hy => ha (hY hy)⟩
      · exact ⟨Or.inr h, h2⟩
  have h2 : a ∉ K \ Y := fun h => ha (Finset.mem_sdiff.mp h).1
  rw [h1, Finset.card_insert_of_notMem h2, pow_succ]
  ring

theorem kmu_insert_ins (p : ℚ) {a : α} {K Y : Finset α} (ha : a ∉ K) (hY : Y ⊆ K) :
    kmu p (insert a K) (insert a Y) = p * kmu p K Y := by
  unfold kmu
  have h1 : insert a K \ insert a Y = K \ Y := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨h | h, h1, h2⟩
      · exact absurd h h1
      · exact ⟨h, h2⟩
    · rintro ⟨h, h2⟩
      exact ⟨Or.inr h, fun hx => ha (hx ▸ h), h2⟩
  rw [h1, Finset.card_insert_of_notMem (fun h => ha (hY h)), pow_succ]
  ring

end Kmu

/-! B2 -/

section B2
variable {α β : Type} [LinearOrder α] [DecidableEq β]

theorem lemmaB2 (p : ℚ) (S : α → ℚ) (Psi : α → α → ℚ) (blk : α → β) {c1 c2 : α}
    (h12 : c1 < c2) (hb : blk c1 = blk c2) :
    ∑ Y ∈ ({c1, c2} : Finset α).powerset, kmu p {c1, c2} Y * inW S Psi blk Y =
      (1 - p) ^ 2 + p * (1 - p) * (S c1 + S c2) + p ^ 2 * S c1 * S c2 * (1 + Psi c1 c2) := by
  have hne : c1 ≠ c2 := h12.ne
  have hn : c1 ∉ ({c2} : Finset α) := by simpa using hne
  have hsing : ∀ f : Finset α → ℚ, ∑ Y ∈ ({c2} : Finset α).powerset, f Y = f ∅ + f {c2} := by
    intro f
    rw [show ({c2} : Finset α) = insert c2 ∅ from rfl,
      Finset.sum_powerset_insert (Finset.notMem_empty c2), Finset.powerset_empty,
      Finset.sum_singleton, Finset.sum_singleton]
  have hsub0 : (∅ : Finset α) ⊆ {c2} := Finset.empty_subset _
  have hsub2 : ({c2} : Finset α) ⊆ {c2} := Finset.Subset.refl _
  have k0 : kmu p {c1, c2} ∅ = (1 - p) ^ 2 := by
    have := kmu_insert_not p hn hsub0
    rw [show ({c1, c2} : Finset α) = insert c1 {c2} from rfl, this]
    simp [kmu]
    ring
  have k2 : kmu p {c1, c2} {c2} = p * (1 - p) := by
    have := kmu_insert_not p hn hsub2
    rw [show ({c1, c2} : Finset α) = insert c1 {c2} from rfl, this]
    simp [kmu]
    ring
  have k1 : kmu p {c1, c2} (insert c1 ∅) = p * (1 - p) := by
    have := kmu_insert_ins p hn hsub0
    rw [show ({c1, c2} : Finset α) = insert c1 {c2} from rfl, this]
    simp [kmu]
  have k12 : kmu p {c1, c2} (insert c1 {c2}) = p ^ 2 := by
    have := kmu_insert_ins p hn hsub2
    rw [show ({c1, c2} : Finset α) = insert c1 {c2} from rfl, this]
    simp [kmu]
    ring
  have w0 : inW S Psi blk ∅ = 1 := by simp [inW]
  have w2 : inW S Psi blk {c2} = S c2 := by
    have : ({c2} : Finset α).filter (fun c' => c2 < c' ∧ blk c' = blk c2) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x hx h => lt_irrefl c2 ((Finset.mem_singleton.mp hx) ▸ h.1)
    simp [inW, this]
  have w1 : inW S Psi blk (insert c1 ∅) = S c1 := by
    show inW S Psi blk {c1} = S c1
    have : ({c1} : Finset α).filter (fun c' => c1 < c' ∧ blk c' = blk c1) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x hx h => lt_irrefl c1 ((Finset.mem_singleton.mp hx) ▸ h.1)
    simp [inW, this]
  have e1 : ({c1, c2} : Finset α).filter (fun c' => c1 < c' ∧ blk c' = blk c1) = {c2} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, h1, _⟩
      · rw [h] at h1
        exact absurd h1 (lt_irrefl _)
      · exact h
    · intro h
      subst h
      exact ⟨Or.inr rfl, h12, hb.symm⟩
  have e2 : ({c1, c2} : Finset α).filter (fun c' => c2 < c' ∧ blk c' = blk c2) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun x hx h => ?_
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx
    · rw [hx] at h
      exact absurd h.1 (not_lt.mpr h12.le)
    · rw [hx] at h
      exact lt_irrefl _ h.1
  have w12 : inW S Psi blk (insert c1 {c2}) = S c1 * S c2 * (1 + Psi c1 c2) := by
    show inW S Psi blk {c1, c2} = _
    unfold inW
    rw [Finset.prod_pair hne, Finset.prod_pair hne, e1, e2, Finset.prod_singleton,
      Finset.prod_empty]
    ring
  rw [Finset.sum_powerset_insert hn, hsing, hsing, k0, k2, k1, k12, w0, w2, w1, w12]
  ring

end B2

/-! B4 -/

section Chain
variable (s : ℕ → ℚ) (b p : ℚ)

def prC (b : ℚ) (Y : Finset ℕ) (i : ℕ) : ℚ := if 0 < i ∧ (i - 1) ∈ Y then 1 + b else 1

def chW (s : ℕ → ℚ) (b : ℚ) (Y : Finset ℕ) : ℚ := ∏ i ∈ Y, (s i * prC b Y i)

def chL (n : ℕ) (t : ℚ) (Y : Finset ℕ) : ℚ := if 0 < n ∧ (n - 1) ∈ Y then t else 1

def chG (s : ℕ → ℚ) (b p : ℚ) (n : ℕ) (t : ℚ) : ℚ :=
  ∑ Y ∈ (range n).powerset, kmu p (range n) Y * chW s b Y * chL n t Y

theorem chL_one (n : ℕ) (Y : Finset ℕ) : chL n 1 Y = 1 := by simp [chL]

theorem chG_zero (t : ℚ) : chG s b p 0 t = 1 := by
  simp [chG, kmu, chW, chL]

theorem sum_pow_range_succ (n : ℕ) (f : Finset ℕ → ℚ) :
    ∑ Y ∈ (range (n + 1)).powerset, f Y =
      ∑ Y ∈ (range n).powerset, f Y + ∑ Y ∈ (range n).powerset, f (insert n Y) := by
  rw [Finset.range_add_one, Finset.sum_powerset_insert Finset.notMem_range_self]

theorem chW_ins (n : ℕ) (Y : Finset ℕ) (hY : Y ⊆ range n) :
    chW s b (insert n Y) = s n * (if 0 < n ∧ (n - 1) ∈ Y then 1 + b else 1) * chW s b Y := by
  have hn : n ∉ Y := fun h => Finset.notMem_range_self (hY h)
  unfold chW
  rw [Finset.prod_insert hn]
  have h1 : ∏ i ∈ Y, (s i * prC b (insert n Y) i) = ∏ i ∈ Y, (s i * prC b Y i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hlt : i < n := Finset.mem_range.mp (hY hi)
    have hiff : (i - 1 ∈ insert n Y) ↔ (i - 1 ∈ Y) := by
      rw [Finset.mem_insert]
      constructor
      · rintro (h | h)
        · omega
        · exact h
      · intro h
        exact Or.inr h
    unfold prC
    simp only [hiff]
  have h2 : prC b (insert n Y) n = if 0 < n ∧ (n - 1) ∈ Y then 1 + b else 1 := by
    have hiff : 0 < n → ((n - 1 ∈ insert n Y) ↔ (n - 1 ∈ Y)) := by
      intro h0
      rw [Finset.mem_insert]
      constructor
      · rintro (h | h)
        · omega
        · exact h
      · intro h
        exact Or.inr h
    unfold prC
    by_cases h0 : 0 < n
    · simp only [h0, true_and, hiff h0]
    · simp [h0]
  rw [h1, h2]

theorem chG_succ (n : ℕ) (t : ℚ) :
    chG s b p (n + 1) t = (1 - p) * chG s b p n 1 + p * s n * t * chG s b p n (1 + b) := by
  have hsplit : chG s b p (n + 1) t =
      ∑ Y ∈ (range n).powerset, kmu p (range (n + 1)) Y * chW s b Y * chL (n + 1) t Y +
      ∑ Y ∈ (range n).powerset, kmu p (range (n + 1)) (insert n Y) * chW s b (insert n Y) *
        chL (n + 1) t (insert n Y) := by
    unfold chG
    exact sum_pow_range_succ n (fun Y => kmu p (range (n + 1)) Y * chW s b Y * chL (n + 1) t Y)
  have h1 : ∑ Y ∈ (range n).powerset, kmu p (range (n + 1)) Y * chW s b Y * chL (n + 1) t Y =
      (1 - p) * chG s b p n 1 := by
    unfold chG
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y hY => ?_
    have hY' : Y ⊆ range n := Finset.mem_powerset.mp hY
    have hn : n ∉ Y := fun h => Finset.notMem_range_self (hY' h)
    have hL : chL (n + 1) t Y = 1 := by simp [chL, hn]
    rw [Finset.range_add_one, kmu_insert_not p Finset.notMem_range_self hY', hL, chL_one]
    ring
  have h2 : ∑ Y ∈ (range n).powerset, kmu p (range (n + 1)) (insert n Y) * chW s b (insert n Y) *
        chL (n + 1) t (insert n Y) = p * s n * t * chG s b p n (1 + b) := by
    unfold chG
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y hY => ?_
    have hY' : Y ⊆ range n := Finset.mem_powerset.mp hY
    have hL : chL (n + 1) t (insert n Y) = t := by simp [chL]
    rw [Finset.range_add_one, kmu_insert_ins p Finset.notMem_range_self hY', hL, chW_ins s b n Y hY']
    unfold chL
    ring
  rw [hsplit, h1, h2]

theorem chG_one (t : ℚ) : chG s b p 1 t = (1 - p) + p * s 0 * t := by
  have h := chG_succ s b p 0 t
  rw [chG_zero, chG_zero] at h
  rw [show (1 : ℕ) = 0 + 1 from rfl, h]
  ring

theorem chG_two :
    chG s b p 2 1 = (1 - p) ^ 2 + p * (1 - p) * (s 0 + s 1) + p ^ 2 * s 0 * s 1 * (1 + b) := by
  have h := chG_succ s b p 1 1
  rw [chG_one, chG_one] at h
  rw [show (2 : ℕ) = 1 + 1 from rfl, h]
  ring

def chPi (s : ℕ → ℚ) (b p : ℚ) : ℕ → ℚ
  | 0 => 0
  | (n + 1) => (p * s n * (1 + b * chPi s b p n)) / (1 - p + p * s n * (1 + b * chPi s b p n))

def chD (s : ℕ → ℚ) (b p : ℚ) (n : ℕ) : ℚ := 1 - p + p * s n * (1 + b * chPi s b p n)

theorem chPi_succ (n : ℕ) :
    chPi s b p (n + 1) = (p * s n * (1 + b * chPi s b p n)) / chD s b p n := rfl

variable {s b p}

theorem chPi_nonneg (hp0 : 0 ≤ p) (hp1 : p < 1) (hs : ∀ i, 0 ≤ s i) (hb : 0 ≤ b) (n : ℕ) :
    0 ≤ chPi s b p n := by
  induction n with
  | zero => simp [chPi]
  | succ n ih =>
    rw [chPi_succ]
    have h1 : 0 ≤ p * s n * (1 + b * chPi s b p n) :=
      mul_nonneg (mul_nonneg hp0 (hs n)) (by nlinarith [mul_nonneg hb ih])
    have h2 : 0 ≤ chD s b p n := by unfold chD; linarith
    exact div_nonneg h1 h2

theorem chD_pos (hp0 : 0 ≤ p) (hp1 : p < 1) (hs : ∀ i, 0 ≤ s i) (hb : 0 ≤ b) (n : ℕ) :
    0 < chD s b p n := by
  have h1 : 0 ≤ p * s n * (1 + b * chPi s b p n) :=
    mul_nonneg (mul_nonneg hp0 (hs n)) (by nlinarith [mul_nonneg hb (chPi_nonneg hp0 hp1 hs hb n)])
  unfold chD
  linarith

theorem lemmaB4 (hp0 : 0 ≤ p) (hp1 : p < 1) (hs : ∀ i, 0 ≤ s i) (hb : 0 ≤ b) (n : ℕ) :
    chG s b p n 1 = ∏ i ∈ range n, chD s b p i ∧
      chG s b p n (1 + b) = chG s b p n 1 * (1 + b * chPi s b p n) := by
  induction n with
  | zero => simp [chG_zero, chPi]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have hD : chD s b p n ≠ 0 := (chD_pos hp0 hp1 hs hb n).ne'
    have hA : chG s b p (n + 1) 1 = chG s b p n 1 * chD s b p n := by
      rw [chG_succ, h2]
      unfold chD
      ring
    refine ⟨?_, ?_⟩
    · rw [hA, h1, Finset.prod_range_succ]
    · rw [chG_succ, h2, hA, chPi_succ]
      have : chG s b p n 1 * chD s b p n * (1 + b * (p * s n * (1 + b * chPi s b p n) / chD s b p n)) =
          chG s b p n 1 * (chD s b p n + b * (p * s n * (1 + b * chPi s b p n))) := by
        field_simp
      rw [this]
      unfold chD
      ring

end Chain

#print axioms lemmaB2
#print axioms chG_succ
#print axioms lemmaB4
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
