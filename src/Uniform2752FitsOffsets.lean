import Uniform2752ChildOffsets

/-! DRAFT (not compiled: no toolchain).  Integer check `fitsK` for the exact-rational overhead bound with
per-node offsets (docs/reduction/ChildRepairOffsets.md).  The offset `k : ℕ → ℕ`, the base `b` and the
per-line overhead `H` are PARAMETERS (no tables).

`workloadK` and `OverheadOK` come from `Uniform2752ChildOffsets` (on main).

`fitsK` is exact (no `workload_le` slack): `fitsK_iff : fitsK = true ↔ (b-1) + workloadK ≤ H/S`, hence
`fitsK_sound` (→ `OverheadOK`) and `fitsK_complete`.  `fitsK_zero`: main's `fits` at offset `k = 0` implies
`fitsK` with `fun _ => 0` (the converse is false in general because `fits` uses `workload_le`). -/
section
namespace Uniform2752.Reuse
open Finset BigOperators
set_option autoImplicit false
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

/-! (1) integer excess: `exInt m n j = m^(n+1) * excess m n j` -/

/-- `m^(n+1) * excess m n j` as an integer: `excess m n 0 = n/m`, and each step subtracts
`tail m n (j+1) = 1 - below m n (j+1) / m^n`. -/
def exInt (m n : ℕ) : ℕ → ℤ
  | 0 => (n : ℤ) * (m : ℤ) ^ n
  | j + 1 => exInt m n j - (m : ℤ) ^ (n + 1) + (m : ℤ) * (Uniform2752.Reuse.below m n (j + 1) : ℤ)

theorem exInt_eq {m : ℕ} (hm : 0 < m) (n j : ℕ) :
    (exInt m n j : ℝ) = (m : ℝ) ^ (n + 1) * Uniform2752.Reuse.excess m n j := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  induction j with
  | zero =>
    rw [exInt, Uniform2752.Reuse.first hm n]
    push_cast
    field_simp
    ring
  | succ j ih =>
    rw [exInt]
    push_cast
    rw [ih]
    have e := Uniform2752.Reuse.excess_diff hm n j
    have b := Uniform2752.Reuse.below_ok hm n (j + 1)
    have e2 : Uniform2752.Reuse.excess m n (j + 1) =
        Uniform2752.Reuse.excess m n j - Uniform2752.Reuse.tail m n (j + 1) := by linarith only [e]
    rw [e2, b]
    ring

/-! (2) weighted sum over the grid, common scale `m^(C+1)` -/

/-- `Σ_{s<N} exInt m ((s+1)/2) (b + k (s+1)) * m^(C - (s+1)/2)`. -/
def wsum (m C b : ℕ) (k : ℕ → ℕ) : ℕ → ℤ
  | 0 => 0
  | s + 1 => wsum m C b k s +
      exInt m ((s + 1) / 2) (b + k (s + 1)) * (m : ℤ) ^ (C - (s + 1) / 2)

theorem wsum_eq {m : ℕ} (hm : 0 < m) (C b : ℕ) (k : ℕ → ℕ) :
    ∀ N, N ≤ C + C → (wsum m C b k N : ℝ) =
      (m : ℝ) ^ (C + 1) * ∑ s ∈ range N,
        Uniform2752.Reuse.excess m ((s + 1) / 2) (b + k (s + 1)) := by
  intro N
  induction N with
  | zero => intro _; simp [wsum]
  | succ N ih =>
    intro hN
    rw [wsum, sum_range_succ]
    push_cast
    rw [ih (by omega), exInt_eq hm]
    have hle : (N + 1) / 2 ≤ C := by omega
    have split : (m : ℝ) ^ (C + 1) = (m : ℝ) ^ (C - (N + 1) / 2) * (m : ℝ) ^ ((N + 1) / 2 + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [split]
    ring

/-! (3) the Boolean check -/

/-- Exact integer check of `S*((b-1) + workloadK C m b k) ≤ H`, scaled by `m^(C+1)`:
`S*(b-1)*m^(C+1) + S*wsum ≤ H*m^(C+1)`.  Only `exInt`/`below` (recursion on naturals) are evaluated. -/
def fitsK (S m C b : ℕ) (k : ℕ → ℕ) (H : ℕ) : Bool :=
  decide ((S : ℤ) * ((b : ℤ) - 1) * (m : ℤ) ^ (C + 1) + (S : ℤ) * wsum m C b k (C + C) ≤
    (H : ℤ) * (m : ℤ) ^ (C + 1))

theorem fitsK_iff {S m C b H : ℕ} (hm : 0 < m) (hS : 0 < S) (k : ℕ → ℕ) :
    fitsK S m C b k H = true ↔ ((b : ℝ) - 1) + workloadK C m b k ≤ (H : ℝ) / S := by
  have sp : (0 : ℝ) < S := by exact_mod_cast hS
  have mp : (0 : ℝ) < (m : ℝ) ^ (C + 1) := by positivity
  have w := wsum_eq hm C b k (C + C) le_rfl
  have wl : workloadK C m b k = ∑ s ∈ range (C + C),
      Uniform2752.Reuse.excess m ((s + 1) / 2) (b + k (s + 1)) := rfl
  unfold fitsK
  rw [decide_eq_true_iff]
  constructor
  · intro h
    have r : ((S : ℝ) * ((b : ℝ) - 1) * (m : ℝ) ^ (C + 1) + (S : ℝ) * ((wsum m C b k (C + C) : ℤ) : ℝ)
        ≤ (H : ℝ) * (m : ℝ) ^ (C + 1)) := by exact_mod_cast h
    rw [w, ← wl] at r
    rw [le_div_iff₀ sp]
    refine (mul_le_mul_iff_of_pos_right (show (0 : ℝ) < (m : ℝ) ^ (C + 1) from mp)).mp ?_
    linarith only [r]
  · intro h
    have h2 := mul_le_mul_of_nonneg_left h (le_of_lt (mul_pos sp mp))
    have e : (S : ℝ) * (m : ℝ) ^ (C + 1) * ((H : ℝ) / S) = (H : ℝ) * (m : ℝ) ^ (C + 1) := by
      field_simp
    rw [e] at h2
    have r : ((S : ℝ) * ((b : ℝ) - 1) * (m : ℝ) ^ (C + 1) + (S : ℝ) * ((wsum m C b k (C + C) : ℤ) : ℝ)
        ≤ (H : ℝ) * (m : ℝ) ^ (C + 1)) := by
      rw [w, ← wl]; linarith only [h2]
    exact_mod_cast r

/-- Soundness: `fitsK = true` gives the exact-rational overhead hypothesis for every `T > 0`. -/
theorem fitsK_sound {S m C b H : ℕ} (hm : 0 < m) (hS : 0 < S) {k : ℕ → ℕ}
    (ok : fitsK S m C b k H = true) : OverheadOK S C m b k H := by
  intro T ht
  have h := (fitsK_iff hm hS k).mp ok
  rw [Nat.cast_add, Nat.cast_sub ht, Nat.cast_one]
  linarith only [h]

/-- Converse: the check loses nothing (take `T = 1`). -/
theorem fitsK_complete {S m C b H : ℕ} (hm : 0 < m) (hS : 0 < S) {k : ℕ → ℕ}
    (oh : OverheadOK S C m b k H) : fitsK S m C b k H = true := by
  refine (fitsK_iff hm hS k).mpr ?_
  have h1 := oh 1 (by norm_num)
  rw [Nat.sub_self, Nat.zero_add, Nat.cast_one] at h1
  linarith only [h1]

/-- `fits` of main (offset `k = 0`, i.e. constant base `b`) implies `fitsK` with `fun _ => 0`.
(The converse fails in general: `fits` goes through the slack `workload_le`.) -/
theorem fitsK_zero {S m C b d : ℕ} (hm : 0 < m) (hS : 0 < S)
    (ok : Uniform2752.Reuse.fits S m C b d = true) :
    fitsK S m C b (fun _ => 0) d = true := by
  refine fitsK_complete hm hS ?_
  intro T ht
  rw [workloadK_zero]
  exact Uniform2752.Reuse.overhead_ok hm hS ok ht

#print axioms exInt_eq
#print axioms wsum_eq
#print axioms fitsK_iff
#print axioms fitsK_sound
#print axioms fitsK_zero
end
end Uniform2752.Reuse
end
