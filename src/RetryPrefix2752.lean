import Uniform2752RetryH
import HonestRetryBound

/-! Prefix-weighted exhaustion of the honest retry loop. One point of X
specifies the whole environment, including any future draws. Only the
weights of skip and retry under a prefix are bounded. -/

namespace Uniform2752.RetryPrefix
open Alias29.SignRetry Finset
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

abbrev Step (S X : Type) := ℕ → ℕ → S → X → Decision S

/-- Remaining fuel and slots include the current attempt. `free` relates
environments that agree on the information retained by the prefix. -/
structure Access (S X : Type) where
  ready : ℕ → ℕ → S → X → Prop
  free : ℕ → ℕ → S → X → X → Prop

variable {S X : Type}

/-- The two counters passed to a step are the predecessors. -/
def fixed (step : Step S X) (x : X) : Visit S Unit :=
  fun n k h _ => step n k h x

def failed (step : Step S X) (n k : ℕ) (h : S) (x : X) : ℝ :=
  if exhausted (fixed step x) n k h (fun _ => ()) then 1 else 0

inductive Next (k : ℕ) : Decision S → ℕ → S → Prop
  | skip (g : S) : Next k (.skip g) (k+1) g
  | retry (g : S) : Next k (.retry g) k g

/-- Restrict the weight to a single observed decision, including the
successor state. No normalization or positive-mass premise is needed. -/
def cell (f : X → Decision S) (W : X → ℝ) (d : Decision S) (x : X) :=
  if f x = d then W x else 0

theorem parts [Fintype X] (f : X → Decision S) (W : X → ℝ)
    (G : Decision S → X → ℝ) :
    (𝔼 x, W x * G (f x) x) = ∑ d ∈ univ.image f, 𝔼 x, cell f W d x * G d x := by
  rw [← expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (f x) (mem_image_of_mem f (mem_univ x))]
  · simp [cell]
  · intro d _ ne
    simp [cell, Ne.symm ne]

namespace Access

variable (a : Access S X) (step : Step S X) (fuel slots : ℕ)

/-- The weight is nonnegative everywhere and is unchanged by any
allowed refresh from a point of its support. -/
def Prefix (n k : ℕ) (h : S) (W : X → ℝ) : Prop :=
  (∀ x, 0 ≤ W x) ∧ ∀ x, W x ≠ 0 →
    a.ready n k h x ∧ ∀ y, a.free n k h x y → W y = W x

/-- Future refreshes preserve the earlier observations and the decision
just made. No condition is imposed after issuing a signature. -/
def Moves : Prop :=
  ∀ n < fuel, ∀ k < slots, ∀ h x, a.ready (n+1) (k+1) h x →
    ∀ j g, Next k (step n k h x) j g →
      a.ready n j g x ∧ ∀ y, a.free n j g x y →
        a.free (n+1) (k+1) h x y ∧ step n k h y = step n k h x

variable {a step fuel slots}

theorem descend (safe : a.Moves step fuel slots)
    {n k j : ℕ} (hn : n < fuel) (hk : k < slots) {h g : S} {W : X → ℝ}
    (ok : a.Prefix (n+1) (k+1) h W) {d : Decision S} (go : Next k d j g) :
    a.Prefix n j g (cell (step n k h) W d) := by
  constructor
  · intro x
    unfold cell
    split
    · exact ok.1 x
    · exact le_rfl
  intro x nz
  by_cases eq : step n k h x = d
  · rw [cell, if_pos eq] at nz
    obtain ⟨ready, same⟩ := ok.2 x nz
    obtain ⟨after, keep⟩ := safe n hn k hk h x ready j g (eq.symm ▸ go)
    refine ⟨after, fun y hy => ?_⟩
    obtain ⟨free, seen⟩ := keep y hy
    rw [cell, cell, seen, same y free]
  · exact (nz (if_neg eq)).elim

variable [Fintype X]

/-- Both rates are averages with the same prefix weight. In particular
the retry bound need not hold separately at every outside table. -/
def Rates (a : Access S X) (step : Step S X) (fuel slots : ℕ) (s r : ℚ) : Prop :=
  ∀ n < fuel, ∀ k < slots, ∀ h W, a.Prefix (n+1) (k+1) h W →
    (𝔼 x, W x * (skipped (step n k h x) : ℝ)) ≤ (𝔼 x, W x) * s ∧
    (𝔼 x, W x * (retried (step n k h x) : ℝ)) ≤ (𝔼 x, W x) * r

variable {s r : ℚ}

private def rest (step : Step S X) (n k : ℕ) : Decision S → X → ℝ
  | .issue => fun _ => 0
  | .skip g => failed step n (k+1) g
  | .retry g => failed step n k g

omit [Fintype X] in
private theorem unfold_failed (step : Step S X) (n k : ℕ) (h : S) (x : X) :
    failed step (n+1) (k+1) h x = rest step n k (step n k h x) x := by
  cases eq : step n k h x <;> simp [failed, exhausted, fixed, eq, rest]

/-- The prefix-weighted bound with the exact retry table. Fuel and the
number of available rejection slots are independent parameters. -/
theorem limitBy (safe : a.Moves step fuel slots) (rates : a.Rates step fuel slots s r)
    (hs : 0 ≤ s) (hr : 0 ≤ r) {n k : ℕ} (hn : n ≤ fuel) (hk : k ≤ slots)
    {h : S} {W : X → ℝ} (ok : a.Prefix n k h W) :
    (𝔼 x, W x * failed step n k h x) ≤ (𝔼 x, W x) * (RetryH.H s r n k : ℝ) := by
  induction n generalizing k h W with
  | zero => simp [failed, exhausted]
  | succ n ih =>
    cases k with
    | zero => simp [failed, exhausted]
    | succ k =>
      let f := step n k h
      let A : ℝ := RetryH.H s r n (k+1)
      let B : ℝ := RetryH.H s r n k
      let price (d : Decision S) (_ : X) := (skipped d : ℝ) * A + (retried d : ℝ) * B
      have step_le : (𝔼 x, W x * failed step (n+1) (k+1) h x) ≤
          𝔼 x, W x * price (f x) x := by
        simp only [unfold_failed]
        rw [parts f W (rest step n k), parts f W price]
        refine sum_le_sum fun d _ => ?_
        have use {j : ℕ} {g : S} (go : Next k d j g) (hj : j ≤ slots) :=
          ih (Nat.le_of_succ_le hn) hj (descend safe hn hk ok go)
        cases d with
        | issue => simp [rest, price, skipped, retried]
        | skip g =>
          simpa only [rest, price, skipped, retried, Rat.cast_one, Rat.cast_zero,
            zero_mul, one_mul, add_zero, ← expect_mul] using use (.skip g) hk
        | retry g =>
          simpa only [rest, price, skipped, retried, Rat.cast_one, Rat.cast_zero,
            zero_mul, one_mul, zero_add, ← expect_mul] using use (.retry g) (Nat.le_of_succ_le hk)
      obtain ⟨skip, retry⟩ := rates n hn k hk h W ok
      have ha : 0 ≤ A := Rat.cast_nonneg.mpr (RetryH.H_nonneg hs hr _ _)
      have hb : 0 ≤ B := Rat.cast_nonneg.mpr (RetryH.H_nonneg hs hr _ _)
      refine step_le.trans ?_
      simp only [price, f, mul_add, ← mul_assoc, expect_add_distrib, ← expect_mul]
      refine (add_le_add (mul_le_mul_of_nonneg_right skip ha)
        (mul_le_mul_of_nonneg_right retry hb)).trans_eq ?_
      rw [RetryH.H_succ, Rat.cast_add, Rat.cast_mul, Rat.cast_mul, mul_add,
        ← mul_assoc, ← mul_assoc]

theorem exhaustBound [Nonempty X] (safe : a.Moves step fuel slots)
    (rates : a.Rates step fuel slots s r) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (h : S) (start : ∀ x, a.ready fuel slots h x) :
    (𝔼 x, failed step fuel slots h x) ≤ (RetryH.H s r fuel slots : ℝ) := by
  have ok : a.Prefix fuel slots h (fun _ => 1) :=
    ⟨fun _ => zero_le_one, fun x _ => ⟨start x, fun _ _ => rfl⟩⟩
  simpa only [one_mul, Fintype.expect_const] using limitBy safe rates hs hr le_rfl le_rfl ok

theorem tail (safe : a.Moves step (2^25) 26)
    (rates : a.Rates step (2^25) 26 s r)
    (hs0 : 0 ≤ s) (hs : s ≤ 1 - 1/120000) (hr0 : 0 ≤ r) (hr : r ≤ 1/10^10)
    {h : S} {W : X → ℝ} (ok : a.Prefix (2^25) 26 h W) :
    (𝔼 x, W x * failed step (2^25) 26 h x) ≤ (𝔼 x, W x) * ((1/2^395 : ℚ) : ℝ) :=
  (limitBy safe rates hs0 hr0 le_rfl le_rfl ok).trans (mul_le_mul_of_nonneg_left
    (Rat.cast_le.mpr (RetryH.tail s r hs0 hs hr0 hr)) (expect_nonneg fun x _ => ok.1 x))

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

/-- The one-step argument only needs the refresh to preserve the
uniform mean. Apply it to the complementary payoff so invariance on the
support of W suffices. -/
theorem weighted (refresh : X → Ω → X)
    (mean : ∀ G : X → ℝ, (𝔼 x, 𝔼 o, G (refresh x o)) = 𝔼 x, G x)
    {W G : X → ℝ} {u : ℝ} (pos : ∀ x, 0 ≤ W x)
    (keep : ∀ x, W x ≠ 0 → ∀ o, W (refresh x o) = W x)
    (bounded : ∀ x, G x ≤ 1)
    (localRate : ∀ x, W x ≠ 0 → (𝔼 o, G (refresh x o)) ≤ u) :
    (𝔼 x, W x * G x) ≤ (𝔼 x, W x) * u := by
  have mono (x o) : W x ≤ W (refresh x o) := by
    by_cases nz : W x = 0
    · exact nz.trans_le (pos _)
    · exact (keep x nz o).symm.le
  have h : (𝔼 x, 𝔼 o, W x * (1 - G (refresh x o))) ≤
      𝔼 x, 𝔼 o, W (refresh x o) * (1 - G (refresh x o)) :=
    expect_le_expect fun x _ => expect_le_expect fun o _ =>
      mul_le_mul_of_nonneg_right (mono x o) (sub_nonneg.mpr (bounded _))
  rw [mean (fun x => W x * (1 - G x))] at h
  simp only [mul_sub, mul_one, expect_sub_distrib, Fintype.expect_const, ← mul_expect] at h
  refine ((sub_le_sub_iff_left _).mp h).trans ?_
  rw [expect_mul]
  refine expect_le_expect fun x _ => ?_
  by_cases nz : W x = 0
  · simp [nz]
  exact mul_le_mul_of_nonneg_left (localRate x nz) (pos x)

/-- Turn local rates on *refreshed* inputs into the two weighted
hypotheses. The refresh can depend on the counters and history. -/
theorem resample (refresh : ℕ → ℕ → S → X → Ω → X)
    (mean : ∀ n < fuel, ∀ k < slots, ∀ h (G : X → ℝ),
      (𝔼 x, 𝔼 o, G (refresh n k h x o)) = 𝔼 x, G x)
    (free : ∀ n < fuel, ∀ k < slots, ∀ h x, a.ready (n+1) (k+1) h x →
      ∀ o, a.free (n+1) (k+1) h x (refresh n k h x o))
    (law : ∀ n < fuel, ∀ k < slots, ∀ h x, a.ready (n+1) (k+1) h x →
      (𝔼 o, (skipped (step n k h (refresh n k h x o)) : ℝ)) ≤ s ∧
      (𝔼 o, (retried (step n k h (refresh n k h x o)) : ℝ)) ≤ r) :
    a.Rates step fuel slots s r := by
  intro n hn k hk h W ok
  have keep (x : X) (nz : W x ≠ 0) (o : Ω) :=
    (ok.2 x nz).2 _ (free n hn k hk h x (ok.2 x nz).1 o)
  have use (x : X) (nz : W x ≠ 0) := law n hn k hk h x (ok.2 x nz).1
  constructor
  · refine weighted _ (mean n hn k hk h) ok.1 keep (fun x => ?_) (fun x nz => (use x nz).1)
    cases step n k h x <;> simp [skipped]
  · refine weighted _ (mean n hn k hk h) ok.1 keep (fun x => ?_) (fun x nz => (use x nz).2)
    cases step n k h x <;> simp [retried]

end Access
#print axioms parts
#print axioms Access.descend
#print axioms Access.limitBy
#print axioms Access.exhaustBound
#print axioms Access.tail
#print axioms Access.weighted
#print axioms Access.resample
end
end Uniform2752.RetryPrefix
