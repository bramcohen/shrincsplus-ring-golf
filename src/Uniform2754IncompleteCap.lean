import Uniform2754IncompleteSlotRoots
import Mathlib.Tactic.IntervalCases
/-!
The capacity function of the Incomplete suffix fold (judeallred-f1, CH40b).

`cap q t w` is a transcription of `cap(q, t, w)` of the source script `deep_shapes.py`, and `total`
of its `total(q, t)`, for levels `t ≤ 45` (the script is defined only there; here larger `t` reads
the level-45 formula).  In the source, `cap(q, t, w)` is the bound it uses for the number of fully
reconstructed sites in a window of `w` consecutive sites at level `t` under load `q`, and
`total(q, t)` the bound for all `2049` sites; they enter the chain through the interval recurrence
of the minimal-cover family, whose slots (`IncompleteSlots.marks`) read `cap` at load 28.

* `total` is the source's loop: start from `total (t+1) + q` and apply `pass` until it no longer
  changes.  `pass` never increases its argument (`pass_le`), so the loop stops within `n + 1` rounds
  from `n`; `total_fixed` states that the value returned is a fixed point of `pass`, which is the
  exit condition of the source's loop.
* `capOk : CapOk cap`: at the thirteen points the slots read, `cap` equals the table
  `IncompleteSlotRoots.capTab`.  This closes the named input `capf` of the suffix theorems.

What is transcribed is the script's arithmetic.  That this arithmetic bounds the number of
reconstructed sites of the process is the source's claim and is not proved here.
-/
namespace Uniform2754.IncompleteCap

open IncompleteSlotRoots

/-- The number of sites. -/
def Wd : ℕ := 2049

/-- One step of the source's inner loop, for span `h`, where `th = total q (t + h)`. -/
def step (q h th n : ℕ) : ℕ :=
  min n ((((List.range h).map fun j => q * min n (2 ^ (j + 1)) * 2 ^ (h - (j + 1))).sum + min n (2 ^ h) * th) / 2 ^ h)

/-- The inner loop over the spans `h = h0, h0 + 1, …`, one per entry of `ts`. -/
def spans (q : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, n => n
  | th :: ts, h, n => spans q ts (h + 1) (step q h th n)

/-- One round of the source's outer loop; `ts` lists `total q (t + h)` for `h = 1, 2, …`. -/
def pass (q : ℕ) (ts : List ℕ) (n : ℕ) : ℕ := spans q (ts.take 11) 1 n

/-- Apply `f` until it no longer changes the value, at most `fuel` times. -/
def settle (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if f n = n then n else settle f fuel (f n)

/-- `total q t` for `t = 45 - d, …, 45`, in that order. -/
def totals (q : ℕ) : ℕ → List ℕ
  | 0 => [2 * q]
  | d + 1 => settle (pass q (totals q d)) ((totals q d).headD 0 + q + 1) ((totals q d).headD 0 + q) :: totals q d

/-- The source's `total(q, t)`, for `t ≤ 45`. -/
def total (q t : ℕ) : ℕ := (totals q (45 - t)).headD 0

/-- The source's `cap(q, t, w)` at distance `d = 45 - t` from the last level. -/
def capD (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, w => min w (q * ((2 * w + Wd - 1) / Wd))
  | d + 1, t, w =>
    if 2 * w ≤ Wd then min (min w (total q t)) ((q + capD q d (t + 1) (2 * w)) / 2) else min w (total q t)

/-- The source's `cap(q, t, w)`, for `t ≤ 45`. -/
def cap (q t w : ℕ) : ℕ := capD q (45 - t) t w

theorem step_le (q h th n : ℕ) : step q h th n ≤ n := min_le_left _ _

theorem spans_le (q : ℕ) (ts : List ℕ) (h n : ℕ) : spans q ts h n ≤ n := by
  induction ts generalizing h n with
  | nil => exact le_refl _
  | cons th ts ih => exact (ih _ _).trans (step_le q h th n)

theorem pass_le (q : ℕ) (ts : List ℕ) (n : ℕ) : pass q ts n ≤ n := spans_le q _ 1 n

/-- With enough fuel, `settle` returns a fixed point of a map that never increases its argument. -/
theorem settle_fixed (f : ℕ → ℕ) (hf : ∀ n, f n ≤ n) (fuel n : ℕ) (h : n < fuel) :
    f (settle f fuel n) = settle f fuel n := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    unfold settle
    split_ifs with g
    · exact g
    · exact ih (f n) (by have := hf n; omega)

/-- **The loop exit.**  Below level 45, `total q t` is a fixed point of the round `pass` over the
totals of the later levels. -/
theorem total_fixed (q d : ℕ) :
    pass q (totals q d) ((totals q (d + 1)).headD 0) = (totals q (d + 1)).headD 0 :=
  settle_fixed _ (pass_le q _) _ _ (Nat.lt_succ_self _)

/-- **The capacity table.**  `cap` agrees with `capTab` wherever the slots read it. -/
theorem capOk : CapOk cap := by
  refine ⟨fun t h1 h2 => ?_, fun t h1 h2 => ?_, by decide +kernel⟩
  · interval_cases t <;> decide +kernel
  · interval_cases t <;> decide +kernel

#print axioms total_fixed
#print axioms capOk

end Uniform2754.IncompleteCap
