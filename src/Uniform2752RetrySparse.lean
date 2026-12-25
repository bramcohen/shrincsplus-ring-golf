import Uniform2754ChainServiceSaltMachineNewRetry
import Uniform2752RetryH

/-! The averaged retry bound with the exact table `H` (replaces `chanceLeft` of `NewSparse`).

`NewSparse` bounds the chance of exhausting the 26 slots by the closed form
`chanceLeft n j = (1 - 1/131072)^n + (1/65536)^(26-j)` at `2^26` attempts.  Here the table is
`Uniform2752RetryH.H s r` with `s = 1 - 1/120000`, `r = 1/10^10` read at `(n, 26 - j)`:

  `chance n j = H n (26 - j)`,   `H (n+1) (k+1) = s * H n (k+1) + r * H n k`.

The statements keep the shape of `limitBy` / `exhaustBound` of `NewSparse`: the abstract
`Access` (`ready`, `free`), the step, the refresh and its stationarity, and the prefix weights
`W` (constant under `free`); the two bounds of `Sparse` (skip mass, retry mass) are taken on the
refreshed draw at a state with positive weight, so they are AVERAGES over the outside, never rates
under a fixed hash (`Uniform2752LoopTail.AbsoluteRates` is not used).  Fuel is the number of
attempts `n` (the ready bound `n <= 2^25`, 26 slots); the end bound is `RetryH.tail`.

Not here: the instances `access.ready`, `refreshFree`, `refreshMean`, `eqFrame`, `rareDraw` of
`NewCharge` / `NewFails` (they are the hypotheses `ready`, `preserves`, `unlocked`, `law`), and
the averaged restatement of `PaidSignAverage` / `PaidLoop.Bound.step` for the sign moment, which
fixes the hash and averages one answer. -/
namespace Uniform2752.RetrySparse
open Uniform2753.Service.Tariff Uniform2753.Service.Tariff.Access
open Uniform2754.Calls Uniform2754.Calls.Retry Finset BigOperators
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option Elab.async false

variable {Hs X Ω : Type}

/-- One attempt restarts (a retry that costs a slot). -/
def restart (f : Frame Hs) : ℝ :=
  match f with
  | .skip _ => 0
  | .fresh _ a | .old a => if a.retry.isSome then 1 else 0

/-- The value after one frame: `v` after a skip, `u` after a retry, `0` after an issue. -/
def proceed (f : Frame Hs) (v u : Hs → ℝ) : ℝ :=
  match f with
  | .skip g => v g
  | .fresh _ a | .old a => a.retry.elim 0 u

variable [Fintype Ω]

/-- The two bounds on a draw: skip mass and retry mass. -/
structure Sparse (draw : Ω → Frame Hs) : Prop where
  skipped : (𝔼 o, (draw o).skipped) ≤ 1 - 1/120000
  retried : (𝔼 o, restart (draw o)) ≤ 1/10000000000

/-- The two weights of `Sparse`. -/
def skipW : ℚ := 1 - 1/120000
def retryW : ℚ := 1/10000000000

/-- The table at `(n, 26 - j)`. -/
def chance (n j : ℕ) : ℝ := ((Uniform2752.RetryH.H skipW retryW n (26 - j) : ℚ) : ℝ)

theorem skipW_nonneg : 0 ≤ skipW := by unfold skipW; norm_num
theorem retryW_nonneg : 0 ≤ retryW := by unfold retryW; norm_num

theorem chance_nonneg (n j : ℕ) : 0 ≤ chance n j :=
  Rat.cast_nonneg.mpr (Uniform2752.RetryH.H_nonneg skipW_nonneg retryW_nonneg _ _)

theorem chance_zero (j : ℕ) : chance 0 j = 1 := by simp [chance]

theorem chance_slots (n j : ℕ) (hj : 26 ≤ j) : chance n j = 1 := by
  simp [chance, Nat.sub_eq_zero_of_le hj]

theorem chance_succ (n j : ℕ) (hj : j < 26) :
    chance (n + 1) j = (skipW : ℝ) * chance n j + (retryW : ℝ) * chance n (j + 1) := by
  unfold chance
  rw [show 26 - j = (26 - (j + 1)) + 1 by omega, Uniform2752.RetryH.H_succ]
  push_cast
  try rfl

/-- The end bound: `2^25` attempts, empty history. -/
theorem chance_end : chance (2^25) 0 ≤ 1/2^395 := by
  have h := Uniform2752.RetryH.tail skipW retryW skipW_nonneg le_rfl retryW_nonneg (by unfold retryW; norm_num)
  have u : ((Uniform2752.RetryH.H skipW retryW (2^25) 26 : ℚ) : ℝ) ≤ ((1/2^395 : ℚ) : ℝ) :=
    Rat.cast_le.mpr h
  simpa [chance] using u

def residualH (f : Frame Hs) (n j : ℕ) : ℝ :=
  proceed f (fun _ => chance n j) (fun _ => chance n (j + 1))

/-- One attempt, averaged over the refreshed outside: the table recurrence. -/
theorem Sparse.boundH {draw : Ω → Frame Hs} (law : Sparse draw) (n j : ℕ) (hj : j < 26) :
    (𝔼 o, residualH (draw o) n j) ≤ chance (n + 1) j := by
  have id (f : Frame Hs) : residualH f n j =
      f.skipped * chance n j + restart f * chance n (j + 1) := by
    cases f with
    | skip => simp [residualH, proceed, Frame.skipped, restart]
    | fresh _ a | old a =>
      rcases a with ⟨c, _ | g⟩ <;> simp [residualH, proceed, Frame.skipped, restart]
  simp_rw [id]
  rw [expect_add_distrib, ← expect_mul, ← expect_mul, chance_succ n j hj]
  have a := chance_nonneg n j
  have b := chance_nonneg n (j + 1)
  have hs : (𝔼 o, (draw o).skipped) ≤ (skipW : ℝ) := by
    unfold skipW
    push_cast
    exact law.skipped
  have hr : (𝔼 o, restart (draw o)) ≤ (retryW : ℝ) := by
    unfold retryW
    push_cast
    exact law.retried
  exact add_le_add (mul_le_mul_of_nonneg_right hs a) (mul_le_mul_of_nonneg_right hr b)

variable (a : Access Hs X) (step : ℕ → ℕ → Hs → X → Frame Hs)

def exhaustedH : ℕ → ℕ → Hs → X → ℝ
  | 0, _, _, _ => 1
  | n + 1, j, h, x => if j < 26 then
      proceed (step n j h x) (fun g => exhaustedH n j g x)
        (fun g => exhaustedH n (j + 1) g x)
    else 1

variable [Fintype X]

def LimitedH : Prop :=
  ∀ n j h, j < 26 → ∀ W : X → ℝ, a.Prefix (n + 1) j h W →
    (𝔼 x, W x * residualH (step n j h x) n j) ≤ (𝔼 x, W x) * chance (n + 1) j

theorem limitByH [Nonempty Ω] (refresh : ℕ → ℕ → Hs → X → Ω → X)
    (preserves : ∀ n j h, j < 26 → ∀ G : X → ℝ,
      (𝔼 x, 𝔼 o, G (refresh n j h x o)) = 𝔼 x, G x)
    (unlocked : ∀ n j h, j < 26 → ∀ x, a.ready (n + 1) j h x → ∀ o,
      a.free (n + 1) j h x (refresh n j h x o))
    (law : ∀ n j h, j < 26 → ∀ x, a.ready (n + 1) j h x →
      Sparse (fun o => step n j h (refresh n j h x o))) : LimitedH a step := by
  intro n j h hj W ok
  have mon (x : X) (o : Ω) : W x ≤ W (refresh n j h x o) := by
    by_cases e : W x = 0
    · exact e.trans_le (ok.1 _)
    have c := ok.2 x e
    exact (c.2 _ (unlocked n j h hj x c.1 o)).symm.le
  refine (conditioned _ (preserves n j h hj) W mon
    (fun x => residualH (step n j h x) n j)).trans ?_
  rw [expect_mul]
  refine expect_le_expect fun x _ => ?_
  by_cases e : W x = 0
  · rw [e, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left ((law n j h hj x (ok.2 x e).1).boundH n j hj) (ok.1 x)

theorem exhaustBoundH (safe : a.Moves step) (lim : LimitedH a step)
    (n j : ℕ) (h : Hs) (W : X → ℝ) (ok : a.Prefix n j h W) :
    (𝔼 x, W x * exhaustedH step n j h x) ≤ (𝔼 x, W x) * chance n j := by
  induction n generalizing j h W with
  | zero =>
    simp only [exhaustedH, mul_one, chance_zero]
    exact le_rfl
  | succ n ih =>
    by_cases lt : j < 26
    · simp only [exhaustedH, if_pos lt]
      refine le_trans ?_ (lim n j h lt W ok)
      let t := step n j h
      let G (f : Frame Hs) (x : X) :=
        proceed f (fun g => exhaustedH step n j g x) (fun g => exhaustedH step n (j + 1) g x)
      change (𝔼 x, W x * G (t x) x) ≤ 𝔼 x, W x * residualH (t x) n j
      rw [parts t W G, parts t W (fun f _ => residualH f n j)]
      refine sum_le_sum fun f _ => ?_
      let V := cell t W f
      have use (k g) (go : Next j f k g) :
          (𝔼 x, V x * exhaustedH step n k g x) ≤ 𝔼 x, V x * chance n k := by
        rw [← expect_mul]
        exact ih k g V (a.descend step safe lt ok go)
      cases f with
      | skip g => exact use j g (.skip g)
      | fresh w a =>
        rcases a with ⟨c, _ | g⟩
        · exact le_rfl
        · exact use _ g (.fresh w c g)
      | old a =>
        rcases a with ⟨c, _ | g⟩
        · exact le_rfl
        · exact use _ g (.old c g)
    · simp only [exhaustedH, if_neg lt, mul_one, chance_slots _ _ (Nat.le_of_not_lt lt)]
      exact le_rfl

/-- `2^25` attempts, empty history, all states ready: exhaustion has average at most `1/2^395`. -/
theorem rarelyH [Nonempty X] (safe : a.Moves step) (lim : LimitedH a step)
    (h : Hs) (ready : ∀ x, a.ready (2^25) 0 h x) :
    (𝔼 x, exhaustedH step (2^25) 0 h x) ≤ 1/2^395 := by
  have ok : a.Prefix (2^25) 0 h (fun _ => 1) :=
    ⟨fun _ => zero_le_one, fun x _ => ⟨ready x, fun _ _ => rfl⟩⟩
  refine le_trans ?_ chance_end
  simpa only [one_mul, Fintype.expect_const] using exhaustBoundH a step safe lim _ _ h _ ok

#print axioms rarelyH
end
end Uniform2752.RetrySparse
