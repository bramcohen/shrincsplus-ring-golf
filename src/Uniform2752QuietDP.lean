import Uniform2752QuietParent
import Uniform2752QuietIterate
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): twenty-fifth step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
"`D_(t+1) = U_c D_t + I_t`": the silent prefixes counted by forward dynamic programming on the signed difference).
Statement first. `ndf d b c = (2 * d + b + 2049 - c) % 2049` is the new difference after a step with helper bit `b` and target bit `c`.
`OkS c r d b` (silent step landing on `r`): `d ≠ 0 ∧ ¬ Excl d b c ∧ ndf d b c = r`; `ExS c r d b` (excluded step landing on `r`):
`Excl d b c ∧ ndf d b c = r`. `dpStep c N r` sums `N d` over the `OkS` pairs `(d, b)` with `d < 2049`; `exSum c N r` over the `ExS` pairs.
`Ndp cs N0 n` is `n` steps of `dpStep` from `N0` with target bits `cs`.
`sum_parent`: `∑ d ∈ range 2049, (if ndf d b c = r then N d else 0) = N ((1025 * (r + c + 2048 * b)) % 2049)` for `r < 2049`.
`dpStep_add_exSum`: if `N 0 = 0` and `r < 2049` then `dpStep c N r + exSum c N r = U c.toNat N r`.
`dpStep_zero`: `dpStep c N 0 = 0`. `Ndp_zero`: if `N0 0 = 0` then `Ndp cs N0 n 0 = 0`.
`Ndp_rec`: if `N0 0 = 0` and `r < 2049` then `Ndp cs N0 (n+1) r + exSum (cs n) (Ndp cs N0 n) r = U (cs n).toNat (Ndp cs N0 n) r`.
The hypotheses are jointly satisfiable (any `N`, `N0` with `N 0 = 0`, `r < 2049`). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- New signed difference after one step. -/
def ndf (d : ℕ) (b c : Bool) : ℕ := (2 * d + b.toNat + 2049 - c.toNat) % 2049

/-- A silent step from difference `d` with helper bit `b` landing on `r`. -/
def OkS (c : Bool) (r d : ℕ) (b : Bool) : Prop := d ≠ 0 ∧ ¬ Excl d b c ∧ ndf d b c = r

/-- An excluded step from difference `d` with helper bit `b` landing on `r`. -/
def ExS (c : Bool) (r d : ℕ) (b : Bool) : Prop := Excl d b c ∧ ndf d b c = r

/-- Silent prefixes counted at the next difference. -/
noncomputable def dpStep (c : Bool) (N : ℕ → ℕ) (r : ℕ) : ℕ :=
  ∑ d ∈ range 2049, ((if OkS c r d false then N d else 0) + (if OkS c r d true then N d else 0))

/-- Prefixes lost at the next difference through excluded transitions. -/
noncomputable def exSum (c : Bool) (N : ℕ → ℕ) (r : ℕ) : ℕ :=
  ∑ d ∈ range 2049, ((if ExS c r d false then N d else 0) + (if ExS c r d true then N d else 0))

/-- `n` steps of `dpStep` with target bits `cs`, from the start counts `N0`. -/
noncomputable def Ndp (cs : ℕ → Bool) (N0 : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => N0
  | n + 1 => dpStep (cs n) (Ndp cs N0 n)

theorem sum_parent (N : ℕ → ℕ) (r : ℕ) (hr : r < 2049) (b c : Bool) :
    ∑ d ∈ range 2049, (if ndf d b c = r then N d else 0) =
      N ((1025 * (r + c.toNat + 2048 * b.toNat)) % 2049) := by
  have h : ∀ d ∈ range 2049, (if ndf d b c = r then N d else 0) =
      (if d = (1025 * (r + c.toNat + 2048 * b.toNat)) % 2049 then N d else 0) := by
    intro d hd
    exact if_congr (nd_iff d r (Finset.mem_range.mp hd) hr b c) rfl rfl
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq',
    if_pos (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))]

theorem step_split (N : ℕ → ℕ) (h0 : N 0 = 0) (c : Bool) (r d : ℕ) (b : Bool) :
    (if ndf d b c = r then N d else 0) =
      (if OkS c r d b then N d else 0) + (if ExS c r d b then N d else 0) := by
  by_cases hd : d = 0
  · subst hd
    simp [h0]
  · by_cases hE : Excl d b c
    · by_cases hn : ndf d b c = r
      · simp [OkS, ExS, hE, hn, hd]
      · simp [OkS, ExS, hE, hn, hd]
    · by_cases hn : ndf d b c = r
      · simp [OkS, ExS, hE, hn, hd]
      · simp [OkS, ExS, hE, hn, hd]

theorem dpStep_add_exSum (c : Bool) (N : ℕ → ℕ) (h0 : N 0 = 0) (r : ℕ) (hr : r < 2049) :
    dpStep c N r + exSum c N r = U c.toNat N r := by
  have key : ∀ d ∈ range 2049,
      ((if OkS c r d false then N d else 0) + (if OkS c r d true then N d else 0)) +
        ((if ExS c r d false then N d else 0) + (if ExS c r d true then N d else 0)) =
      (if ndf d false c = r then N d else 0) + (if ndf d true c = r then N d else 0) := by
    intro d _
    rw [step_split N h0 c r d false, step_split N h0 c r d true]
    exact Nat.add_add_add_comm _ _ _ _
  unfold dpStep exSum
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl key, Finset.sum_add_distrib,
    sum_parent N r hr false c, sum_parent N r hr true c]
  unfold U
  simp only [Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.add_zero, Nat.mul_one]

theorem nd_zero (d : ℕ) (hd : d < 2049) (b c : Bool) (hn : ndf d b c = 0) : d = 0 ∨ Excl d b c := by
  have h := (nd_iff d 0 hd (by decide) b c).mp hn
  cases b <;> cases c <;> simp only [Bool.toNat_true, Bool.toNat_false] at h <;> norm_num at h <;>
    simp [Excl, h]

theorem dpStep_zero (c : Bool) (N : ℕ → ℕ) : dpStep c N 0 = 0 := by
  unfold dpStep
  refine Finset.sum_eq_zero (fun d hd => ?_)
  have hd2 := Finset.mem_range.mp hd
  have n1 : ¬ OkS c 0 d false := fun ⟨h1, h2, h3⟩ => (nd_zero d hd2 false c h3).elim h1 h2
  have n2 : ¬ OkS c 0 d true := fun ⟨h1, h2, h3⟩ => (nd_zero d hd2 true c h3).elim h1 h2
  simp [n1, n2]

theorem Ndp_zero (cs : ℕ → Bool) (N0 : ℕ → ℕ) (h0 : N0 0 = 0) : ∀ n, Ndp cs N0 n 0 = 0 := by
  intro n
  cases n with
  | zero => exact h0
  | succ n => exact dpStep_zero (cs n) (Ndp cs N0 n)

theorem Ndp_rec (cs : ℕ → Bool) (N0 : ℕ → ℕ) (h0 : N0 0 = 0) (n r : ℕ) (hr : r < 2049) :
    Ndp cs N0 (n + 1) r + exSum (cs n) (Ndp cs N0 n) r = U (cs n).toNat (Ndp cs N0 n) r :=
  dpStep_add_exSum (cs n) (Ndp cs N0 n) (Ndp_zero cs N0 h0 n) r hr

#print axioms sum_parent
#print axioms dpStep_add_exSum
#print axioms Ndp_rec
end Short2755.Primary.RootGame.Alias29.Reentry
