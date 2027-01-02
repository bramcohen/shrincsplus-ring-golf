import Lean.ToExpr
import ImageStreamCodec2752
import Uniform2752InteriorBandSieveMinimal

/-!
Sparse tables for `minimal()`. A table is a list of `(idx, count)`, indices
strictly decreasing, with `idx = m·129 + g`. `encT` packs it in 72-bit fields;
when a table packs to the dense root number of `(z1, a1, e)` (checked per `z1`
in the `SieveMinimalTable` modules), `minimal` at a key is the table entry at
its index (`minimal_of_table`).

`support_az`: every chain has first and last ages plus one at most 6, so the
keys of `minimal` lie in `a1, z1 < 7`, `e ≤ 2`, `g ≤ 128`.
-/

namespace Uniform2752InteriorBandSieveMinimalSparse
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveMinimal

def encT : List (Nat × Nat) → Nat
  | [] => 0
  | (i, c) :: T => c * 2 ^ (FW * i) + encT T

def lookT (t : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, c) :: T => if i = t then c else lookT t T

/-- Indices strictly decreasing and below `B`, entries below `2^72`. -/
def WF : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | B, (i, c) :: T => decide (i < B) && decide (c < 2 ^ FW) && WF i T

theorem WF_cons {B i c : Nat} {T : List (Nat × Nat)} (h : WF B ((i, c) :: T) = true) :
    i < B ∧ c < 2 ^ FW ∧ WF i T = true := by
  simp only [WF, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem WF_mono {B B' : Nat} (hB : B ≤ B') : ∀ T, WF B T = true → WF B' T = true
  | [] => fun _ => rfl
  | (i, c) :: T => fun h => by
    obtain ⟨h1, h2, h3⟩ := WF_cons h
    simp only [WF, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by omega, h2⟩, h3⟩

theorem encT_lt : ∀ B T, WF B T = true → encT T < 2 ^ (FW * B)
  | _, [] => fun _ => Nat.pow_pos (by decide)
  | B, (i, c) :: T => fun h => by
    obtain ⟨h1, h2, h3⟩ := WF_cons h
    have ih := encT_lt i T h3
    simp only [encT]
    have hc : c * 2 ^ (FW * i) + encT T < 2 ^ FW * 2 ^ (FW * i) := by
      have : c * 2 ^ (FW * i) + 2 ^ (FW * i) ≤ 2 ^ FW * 2 ^ (FW * i) := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ h2
      omega
    have : 2 ^ FW * 2 ^ (FW * i) ≤ 2 ^ (FW * B) := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by simp only [FW]; omega)
    omega

theorem lookT_of_lt (t : Nat) : ∀ B T, WF B T = true → B ≤ t → lookT t T = 0
  | _, [] => fun _ _ => rfl
  | B, (i, c) :: T => fun h ht => by
    obtain ⟨h1, _, h3⟩ := WF_cons h
    simp only [lookT, if_neg (show i ≠ t by omega)]
    exact lookT_of_lt t i T h3 (by omega)

/-- Reading a field of a packed table. -/
theorem extract (t : Nat) : ∀ B T, WF B T = true → (encT T >>> (FW * t)) % 2 ^ FW = lookT t T
  | _, [] => fun _ => by simp [encT, lookT]
  | B, (i, c) :: T => fun h => by
    obtain ⟨h1, h2, h3⟩ := WF_cons h
    have hR : 0 < 2 ^ (FW * t) := Nat.pow_pos (by decide)
    simp only [encT, lookT, Nat.shiftRight_eq_div_pow]
    rcases Nat.lt_trichotomy t i with hti | rfl | hti
    · -- the head lies above field `t`
      rw [if_neg (show i ≠ t by omega)]
      have hp : 2 ^ (FW * i) = 2 ^ (FW * t) * (2 ^ FW * 2 ^ (FW * (i - t - 1))) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        congr 1
        simp only [FW]
        omega
      rw [hp, Nat.add_comm, show c * (2 ^ (FW * t) * (2 ^ FW * 2 ^ (FW * (i - t - 1)))) =
        2 ^ (FW * t) * (2 ^ FW * (c * 2 ^ (FW * (i - t - 1)))) by
          rw [Nat.mul_comm c, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm c]]
      rw [Nat.add_mul_div_left _ _ hR, Nat.add_mul_mod_self_left, ← Nat.shiftRight_eq_div_pow]
      exact extract t i T h3
    · -- the head is field `t`
      rw [if_pos rfl]
      have hlt := encT_lt t T h3
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hlt, Nat.zero_add]
      exact Nat.mod_eq_of_lt h2
    · -- every field lies below `t`
      have hW : WF (i + 1) ((i, c) :: T) = true := by
        simp only [WF, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨by omega, h2⟩, h3⟩
      have hl := lookT_of_lt t (i + 1) _ hW (by omega)
      simp only [lookT] at hl
      rw [hl]
      have hlt := encT_lt (i + 1) _ hW
      have : 2 ^ (FW * (i + 1)) ≤ 2 ^ (FW * t) := Nat.pow_le_pow_right (by decide) (by simp only [FW]; omega)
      simp only [encT] at hlt
      rw [Nat.div_eq_of_lt (by omega)]
      rfl

theorem age_lt (j : Nat) : age j < 6 := by
  by_cases hj : j < NA
  · exact (arc_bounds j hj).2.2
  · have : arcs.length ≤ j := by rw [arcs_length]; omega
    simp only [age, arcAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none this, Option.getD_none]
    decide

/-- First and last ages plus one are at most 6. -/
theorem support_az : ∀ n l, NA + 1 - l = n → ∀ p z, ∀ x ∈ minList l p z,
    x.2.2.1 ≤ 6 ∧ x.2.2.2.1 ≤ 6 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l hn p z x hx
    rcases mem_minList hx with rfl | ⟨j, hj, hok, y, hy, rfl⟩
    · have := age_lt (l - 1)
      simp only [baseKey]
      constructor
      · omega
      · split <;> omega
    · have h1 := (ok_spec hok).1
      have hy' := ih (NA + 1 - (j + 1)) (by omega) (j + 1) rfl _ _ y hy
      have := age_lt j
      simp only [stepKey]
      constructor
      · split <;> omega
      · exact hy'.2

/-- `minimal` is zero outside `g ≤ 128`, `e ≤ 2`, `a1, z1 ≤ 6`. -/
theorem minimal_box {m g a1 z1 e : Nat} (h : minimal m g a1 z1 e ≠ 0) :
    g ≤ 128 ∧ e ≤ 2 ∧ a1 ≤ 6 ∧ z1 ≤ 6 := by
  have hx : (m, g, a1, z1, e) ∈ minList 0 0 false := by
    apply List.count_pos_iff.mp
    exact Nat.pos_of_ne_zero h
  have h1 := support _ 0 rfl 0 false _ hx
  have h2 := support_az _ 0 rfl 0 false _ hx
  simp only [hiOf, width] at h1 h2
  omega

/-- A table that packs to the root number gives `minimal` by lookup. -/
theorem minimal_of_table {m g a1 z1 e B : Nat} {T : List (Nat × Nat)} (hg : g < GS) (he : e ≤ 2)
    (hT : WF B T = true) (hP : pick e (rootTri z1 a1) = encT T) :
    minimal m g a1 z1 e = lookT (m * GS + g) T := by
  rw [← minimal_eq]
  unfold count
  rw [if_pos ⟨hg, he⟩, hP]
  exact extract _ B T hT

namespace FastLit
open Lean
scoped instance (priority := high) natToExpr : ToExpr Nat where
  toTypeExpr := .const ``Nat []
  toExpr n := mkRawNatLit n
end FastLit

/-- Unpack a `FW`-bit-packed `Nat` into strictly decreasing `(idx, count)` pairs. -/
def unpackMinimalNat (n : Nat) : List (Nat × Nat) :=
  let mask := 2 ^ FW - 1
  let rec go (cur idx : Nat) (acc : List (Nat × Nat)) : List (Nat × Nat) :=
    if h : cur = 0 then acc
    else
      let v := cur &&& mask
      let acc' := if v == 0 then acc else (idx, v) :: acc
      go (cur >>> FW) (idx + 1) acc'
  termination_by cur
  decreasing_by
    simp only [Nat.shiftRight_eq_div_pow, FW]
    exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
  go n 0 []

/-- Build all 21 sparse tables `(a1 ∈ 0..6, e ∈ 0..2)` directly from `rootTri z1 a1` for `eval%`. -/
def buildMinimalAll (z1 : Nat) : List (List (Nat × Nat)) :=
  (List.range 7).flatMap fun a1 =>
    let tri := rootTri z1 a1
    (List.range 3).map fun e => unpackMinimalNat (pick e tri)

end Uniform2752InteriorBandSieveMinimalSparse
