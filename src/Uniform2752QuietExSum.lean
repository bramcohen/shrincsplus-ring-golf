import Uniform2752QuietDP

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): twenty-seventh step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
the excluded transitions of the table: `c = 0`: `(1024,1), (1025,0), (1025,1)` to offsets `0, 1, 2`;
`c = 1`: `(1025,0), (1024,1), (1024,0)` to offsets `0, -1, -2`).
Statement first. `exs_ff`, `exs_ft`, `exs_tf`, `exs_tt`: the excluded step `ExS c r d b` for `(c, b) = (false,false), (false,true),
(true,false), (true,true)` is `d = 1025 ∧ r = 1`, `(d = 1024 ∧ r = 0) ∨ (d = 1025 ∧ r = 2)`,
`(d = 1025 ∧ r = 0) ∨ (d = 1024 ∧ r = 2047)`, `d = 1024 ∧ r = 2048`.
`exSum_false`: `exSum false N r = (if r = 0 then N 1024 else 0) + (if r = 1 ∨ r = 2 then N 1025 else 0)`.
`exSum_true`: `exSum true N r = ((if r = 2047 then N 1024 else 0) + (if r = 2048 then N 1024 else 0)) + (if r = 0 then N 1025 else 0)`.
The hypotheses are jointly satisfiable (any `N`, `r`). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem exs_ff (r d : ℕ) : ExS false r d false ↔ (d = 1025 ∧ r = 1) := by
  simp only [ExS, Excl, ndf, Bool.toNat_true, Bool.toNat_false]
  omega

theorem exs_ft (r d : ℕ) : ExS false r d true ↔ ((d = 1024 ∧ r = 0) ∨ (d = 1025 ∧ r = 2)) := by
  by_cases h1 : d = 1024
  · subst h1
    simp only [ExS, Excl, ndf, Bool.toNat_true, Bool.toNat_false]
    omega
  · by_cases h2 : d = 1025
    · subst h2
      simp only [ExS, Excl, ndf, Bool.toNat_true, Bool.toNat_false]
      omega
    · simp only [ExS, Excl]
      constructor
      · rintro ⟨h | h, _⟩ <;> omega
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega

theorem exs_tf (r d : ℕ) : ExS true r d false ↔ ((d = 1025 ∧ r = 0) ∨ (d = 1024 ∧ r = 2047)) := by
  by_cases h1 : d = 1024
  · subst h1
    simp only [ExS, Excl, ndf, Bool.toNat_true, Bool.toNat_false]
    omega
  · by_cases h2 : d = 1025
    · subst h2
      simp only [ExS, Excl, ndf, Bool.toNat_true, Bool.toNat_false]
      omega
    · simp only [ExS, Excl]
      constructor
      · rintro ⟨h | h, _⟩ <;> omega
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega

theorem exs_tt (r d : ℕ) : ExS true r d true ↔ (d = 1024 ∧ r = 2048) := by
  simp only [ExS, Excl, ndf, Bool.toNat_true, Bool.toNat_false]
  omega

theorem exSum_false (N : ℕ → ℕ) (r : ℕ) :
    exSum false N r = (if r = 0 then N 1024 else 0) + (if r = 1 ∨ r = 2 then N 1025 else 0) := by
  have h : ∀ d ∈ range 2049,
      ((if ExS false r d false then N d else 0) + (if ExS false r d true then N d else 0)) =
        (if d = 1024 then (if r = 0 then N 1024 else 0) else 0) +
          (if d = 1025 then (if r = 1 ∨ r = 2 then N 1025 else 0) else 0) := by
    intro d _
    simp only [exs_ff, exs_ft]
    by_cases h1 : d = 1024
    · subst h1
      split_ifs <;> omega
    · by_cases h2 : d = 1025
      · subst h2
        split_ifs <;> omega
      · split_ifs <;> omega
  unfold exSum
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq']

theorem exSum_true (N : ℕ → ℕ) (r : ℕ) :
    exSum true N r = ((if r = 2047 then N 1024 else 0) + (if r = 2048 then N 1024 else 0)) +
      (if r = 0 then N 1025 else 0) := by
  have h : ∀ d ∈ range 2049,
      ((if ExS true r d false then N d else 0) + (if ExS true r d true then N d else 0)) =
        (if d = 1024 then ((if r = 2047 then N 1024 else 0) + (if r = 2048 then N 1024 else 0)) else 0) +
          (if d = 1025 then (if r = 0 then N 1025 else 0) else 0) := by
    intro d _
    simp only [exs_tf, exs_tt]
    by_cases h1 : d = 1024
    · subst h1
      split_ifs <;> omega
    · by_cases h2 : d = 1025
      · subst h2
        split_ifs <;> omega
      · split_ifs <;> omega
  unfold exSum
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq']

#print axioms exSum_false
#print axioms exSum_true
end Short2755.Primary.RootGame.Alias29.Reentry
