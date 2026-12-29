import Uniform2752PhysKind
import Uniform2752PhysSheet
import Uniform2752PhysVisit

/-!
The frame law of a physical sheet from the redesign's interfaces (`docs/reduction/FSOwnerImage2752.md`
§5, `FSOwnerRedesign2752.md` "Physical recurrence"). Each digest is skipped, a fresh paid visit
(all four stages fresh) at width `w`, or a shared paid visit at stratum `i < 3`: stages above `i`
replay an earlier success at the same address, the fresh tail starts at `i`.

Interfaces (hypotheses, stated per level `j` and digest):

* `Selector P p j` (§2 selector `select'`, §5 history union):
  `pr skip ≤ 1 − acc + acc j/360`, `pr (fresh w) ≤ acc·wt w`,
  `pr (shared i) ≤ j·acc·mᵢ` with `mᵢ = 6/2160·{6/(4992·512), 1/512, 1}`, and `i < 3`.
* `FreshVisit P p a w u` (§5 `stagePrice`, `paidPrice`): the attempt is a `Visit4` of four uniform
  blocks (`Ω ≃ B₃×B₂×B₁×B₀`) whose stages are priced at `(aₖ, fₖ)`, owner `(z_w α, z_w β)`.
* `SharedVisit P p a i w u` (§5 `replay`, `stagePrice`): the same with stages `k > i` replayed
  (always succeed, debit ≤ `hard k`) and stages `k ≤ i` priced.

Results:

* `Plan.law`: from `Selector` and the per-digest `Prices` (paidPrice), `P.Law p.frame j`.
* `fresh_price`, `shared_price`: paidPrice from the visit interfaces (`Visit4.compose`).
* `law_of_visits`, `remaining_of_visits`: the frame law and `R·run ≤ R^(BUDGET_SIGN − a₀)` from
  `Selector`, `FreshVisit` and `SharedVisit` alone.
-/
set_option autoImplicit false

namespace Uniform2752.PhysPlan
open Uniform2754.Calls (R rate_one Width)
open Uniform2754.Calls.Retry (Frame Attempt widthIndex run)
open Uniform2752.PhysSheet (Phys mStrat mStrat_nonneg)
open Uniform2752.PhysSheet.Phys
open Uniform2752.PhysVisit (Visit4 chain replay_price)
open Finset BigOperators ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

structure Plan (H Ω : Type) where
  kind : BitVec 256 → Kind
  skip : BitVec 256 → H
  play : BitVec 256 → Ω → Attempt H

variable {H Ω : Type} [Fintype Ω] [Nonempty Ω]

namespace Plan
variable (p : Plan H Ω)

def frame (a : BitVec 256 × Ω) : Frame H :=
  match p.kind a.1 with
  | .skip => .skip (p.skip a.1)
  | .fresh w => .fresh w (p.play a.1 a.2)
  | .shared _ _ => .old (p.play a.1 a.2)

def cost (u : ℝ) (a : BitVec 256) : ℝ := 𝔼 x, (p.play a x).pay (fun _ => u)
end Plan

/-- **The selector and history interface** at level `j`. -/
structure Selector (P : Phys) (p : Plan H Ω) (j : ℕ) : Prop where
  skip : pr (fun a => p.kind a = .skip) ≤ (P.skipMass j : ℝ)
  fresh : ∀ w, pr (fun a => p.kind a = .fresh w) ≤ ((P.S.acc * P.S.wt (widthIndex w) : ℚ) : ℝ)
  shared : ∀ i < 3, pr (fun a => ∃ w, p.kind a = .shared i w) ≤
    ((j * (P.S.acc * mStrat i) : ℚ) : ℝ)
  range : ∀ a i w, p.kind a = .shared i w → i < 3

/-- **paidPrice** per digest at continuation `u`. -/
structure Prices (P : Phys) (p : Plan H Ω) (u : ℚ) : Prop where
  fresh : ∀ a w, p.kind a = .fresh w → p.cost u a ≤ (P.Y 3 (P.S.z w.row) u : ℝ)
  shared : ∀ a i w, p.kind a = .shared i w →
    p.cost u a ≤ ((P.tailH i * P.Y i (P.S.z w.row) u : ℚ) : ℝ)

omit [Fintype Ω] [Nonempty Ω] in
theorem z_max {P : Phys} (hP : P.Valid) (w : Width) : P.S.z w.row ≤ 6/5 * P.Z := by
  cases w
  · exact hP.wmax 0 (by decide)
  · exact hP.wmax 1 (by decide)
  · exact hP.wmax 2 (by decide)

omit [Fintype Ω] [Nonempty Ω] in
theorem Yone_w {P : Phys} (hP : P.Valid) {j : ℕ} (hj : j < 26) (w : Width) {i : ℕ} (hi : i < 3) :
    1 ≤ P.Y i (P.S.z w.row) (P.Uq (j+1)) := by
  cases w
  · exact hP.Yone j hj 0 (by decide) i hi
  · exact hP.Yone j hj 1 (by decide) i hi
  · exact hP.Yone j hj 2 (by decide) i hi

omit [Fintype Ω] [Nonempty Ω] in
private theorem ex_ite (Q : BitVec 256 → Prop) (c : ℝ) :
    (𝔼 a, if Q a then c else 0) = pr Q * c := by
  rw [pr, expect_mul]
  exact Finset.expect_congr rfl fun a _ => by split <;> simp

/-- **The frame law from the selector and paidPrice.** -/
theorem Plan.law {P : Phys} (hP : P.Valid) (p : Plan H Ω) {j : ℕ} (hj : j < 26)
    (sel : Selector P p j) (hpr : Prices P p (P.Uq (j+1))) : P.Law p.frame j := by
  set u := P.Uq (j+1) with hu_def
  have hu : 0 ≤ u := zero_le_one.trans (hP.Uone (j+1) (by omega))
  constructor
  · have e : (𝔼 a, (p.frame a).skipped) = pr (fun a => p.kind a = .skip) := by
      rw [ex_prod, pr]
      refine Finset.expect_congr rfl fun a _ => ?_
      cases e : p.kind a <;> simp [Plan.frame, e, Frame.skipped]
    rw [e]
    exact sel.skip
  · let cw : Width → ℚ := fun w => P.Y 3 (P.S.z w.row) u
    let cs : ℕ → ℚ := fun i => 6/5 * P.tailH i * P.Y i P.Z u
    have cw0 : ∀ w, 0 ≤ (cw w : ℝ) := fun w => by
      exact_mod_cast Y_nonneg hP (Uniform2752.PhysSheet.z_nonneg _ _) hu 3
    have cs0 : ∀ i, 0 ≤ (cs i : ℝ) := fun i => by
      simp only [cs]
      exact_mod_cast mul_nonneg (mul_nonneg (by norm_num) (tailH_nonneg (P := P) i))
        (Y_nonneg hP (Z_nonneg hP) hu i)
    let g : BitVec 256 → ℝ := fun a =>
      (if p.kind a = .fresh .w16 then (cw .w16 : ℝ) else 0) +
      (if p.kind a = .fresh .w32 then (cw .w32 : ℝ) else 0) +
      (if p.kind a = .fresh .w64 then (cw .w64 : ℝ) else 0) +
      (if ∃ w, p.kind a = .shared 0 w then (cs 0 : ℝ) else 0) +
      (if ∃ w, p.kind a = .shared 1 w then (cs 1 : ℝ) else 0) +
      (if ∃ w, p.kind a = .shared 2 w then (cs 2 : ℝ) else 0)
    have point : ∀ a, (𝔼 x, paidCost (u : ℝ) (p.frame (a, x))) ≤ g a := by
      intro a
      cases e : p.kind a with
      | skip => simp [g, Plan.frame, e, paidCost, Frame.newCost, Frame.oldCost]
      | fresh w =>
        have k := hpr.fresh a w e
        cases w <;> simpa [g, Plan.frame, e, paidCost, Frame.newCost, Frame.oldCost, Plan.cost]
          using k
      | shared i w =>
        have hi := sel.range a i w e
        have k := (hpr.shared a i w e).trans (Rat.cast_le.mpr
          (mul_le_mul_of_nonneg_left (Y_max hP (z_max hP w) hu i) (tailH_nonneg i)))
        have k' : p.cost u a ≤ (cs i : ℝ) := k.trans_eq (by simp only [cs]; push_cast; ring)
        interval_cases i <;>
          simpa [g, Plan.frame, e, paidCost, Frame.newCost, Frame.oldCost, Plan.cost] using k'
    calc
      (𝔼 a, paidCost (u : ℝ) (p.frame a)) = 𝔼 a, 𝔼 x, paidCost (u : ℝ) (p.frame (a, x)) :=
        ex_prod _
      _ ≤ 𝔼 a, g a := Finset.expect_le_expect fun a _ => point a
      _ = pr (fun a => p.kind a = .fresh .w16) * cw .w16 +
          pr (fun a => p.kind a = .fresh .w32) * cw .w32 +
          pr (fun a => p.kind a = .fresh .w64) * cw .w64 +
          pr (fun a => ∃ w, p.kind a = .shared 0 w) * cs 0 +
          pr (fun a => ∃ w, p.kind a = .shared 1 w) * cs 1 +
          pr (fun a => ∃ w, p.kind a = .shared 2 w) * cs 2 := by
        simp only [g, expect_add_distrib, ex_ite]
      _ ≤ ((P.S.acc * P.S.wt 0 : ℚ) : ℝ) * cw .w16 + ((P.S.acc * P.S.wt 1 : ℚ) : ℝ) * cw .w32 +
          ((P.S.acc * P.S.wt 2 : ℚ) : ℝ) * cw .w64 +
          ((j * (P.S.acc * mStrat 0) : ℚ) : ℝ) * cs 0 +
          ((j * (P.S.acc * mStrat 1) : ℚ) : ℝ) * cs 1 +
          ((j * (P.S.acc * mStrat 2) : ℚ) : ℝ) * cs 2 := by
        exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right (sel.fresh .w16) (cw0 _))
          (mul_le_mul_of_nonneg_right (sel.fresh .w32) (cw0 _)))
          (mul_le_mul_of_nonneg_right (sel.fresh .w64) (cw0 _)))
          (mul_le_mul_of_nonneg_right (sel.shared 0 (by norm_num)) (cs0 0)))
          (mul_le_mul_of_nonneg_right (sel.shared 1 (by norm_num)) (cs0 1)))
          (mul_le_mul_of_nonneg_right (sel.shared 2 (by norm_num)) (cs0 2))
      _ = ((P.S.acc * P.y j u : ℚ) : ℝ) := by
        have avg := Y_avg hP 3 u
        rw [← Rat.cast_mul, ← Rat.cast_mul, ← Rat.cast_mul, ← Rat.cast_mul, ← Rat.cast_mul,
          ← Rat.cast_mul, ← Rat.cast_add, ← Rat.cast_add, ← Rat.cast_add, ← Rat.cast_add,
          ← Rat.cast_add]
        congr 1
        simp only [cw, cs, Width.row, Phys.y]
        rw [← avg]
        ring

#print axioms Plan.law

/-! ### paidPrice from the visit interfaces -/

/-- Fresh stage factors: owner `(z_w α, z_w β)`, then `(aₖ, fₖ)`. -/
def freshA (P : Phys) (w : Width) : ℕ → ℝ
  | 0 => (P.S.z w.row * P.alpha : ℚ)
  | k+1 => (P.a (k+1) : ℚ)

def freshF (P : Phys) (w : Width) : ℕ → ℝ
  | 0 => (P.S.z w.row * P.beta : ℚ)
  | k+1 => (P.f (k+1) : ℚ)

/-- Shared stage factors at stratum `i`: replayed stages `k > i` pay `(Hₖ, 0)`. -/
def sharedA (P : Phys) (i : ℕ) (w : Width) (k : ℕ) : ℝ :=
  if i < k then (P.H k : ℝ) else freshA P w k

def sharedF (P : Phys) (i : ℕ) (w : Width) (k : ℕ) : ℝ :=
  if i < k then 0 else freshF P w k

omit [Fintype Ω] [Nonempty Ω] in
theorem chain_fresh (P : Phys) (w : Width) (u : ℚ) (k : ℕ) :
    chain (freshA P w) (freshF P w) (P.S.z 7) u k = (P.Y k (P.S.z w.row) u : ℝ) := by
  induction k with
  | zero => simp only [chain, freshA, freshF, Phys.Y]; push_cast; ring
  | succ k ih => simp only [chain, freshA, freshF, Phys.Y]; rw [ih]; push_cast; ring

omit [Fintype Ω] [Nonempty Ω] in
theorem chain_low (P : Phys) (i : ℕ) (w : Width) (u : ℚ) (k : ℕ) (hk : k ≤ i) :
    chain (sharedA P i w) (sharedF P i w) (P.S.z 7) u k =
      chain (freshA P w) (freshF P w) (P.S.z 7) u k := by
  induction k with
  | zero => simp [chain, sharedA, sharedF]
  | succ k ih =>
    have h1 : ¬ i < k+1 := by omega
    simp only [chain, sharedA, sharedF, if_neg h1]
    rw [ih (by omega)]

omit [Fintype Ω] [Nonempty Ω] in
theorem chain_high (P : Phys) (i : ℕ) (w : Width) (u : ℚ) (k : ℕ) (hk : i < k+1) :
    chain (sharedA P i w) (sharedF P i w) (P.S.z 7) u (k+1) =
      (P.H (k+1) : ℝ) * chain (sharedA P i w) (sharedF P i w) (P.S.z 7) u k := by
  simp only [chain, sharedA, sharedF, if_pos hk, zero_mul, add_zero]

/-- The interface of a fresh paid visit: four uniform blocks, each stage priced. -/
def FreshVisit (P : Phys) (p : Plan H Ω) (a : BitVec 256) (w : Width) (u : ℚ) : Prop :=
  ∃ (B3 B2 B1 B0 : Type) (_ : Fintype B3) (_ : Fintype B2) (_ : Fintype B1) (_ : Fintype B0)
    (_ : Nonempty B3) (_ : Nonempty B2) (_ : Nonempty B1) (_ : Nonempty B0)
    (e : Ω ≃ B3 × B2 × B1 × B0) (v : Visit4 B3 B2 B1 B0 H),
    (∀ x, p.play a x = v.attempt (e x)) ∧ v.Priced (freshA P w) (freshF P w) u

/-- **replay**: the stages above the stratum always succeed with debit at most `hard k`. -/
structure Replayed (P : Phys) {B3 B2 B1 B0 : Type} (v : Visit4 B3 B2 B1 B0 H) (i : ℕ) : Prop where
  r3 : i < 3 → ∀ b3, v.ok3 b3 = true ∧ v.d3 b3 ≤ P.hard 3
  r2 : i < 2 → ∀ b3 b2, v.ok3 b3 = true → v.ok2 b3 b2 = true ∧ v.d2 b3 b2 ≤ P.hard 2
  r1 : i < 1 → ∀ b3 b2 b1, v.ok3 b3 = true → v.ok2 b3 b2 = true →
    v.ok1 b3 b2 b1 = true ∧ v.d1 b3 b2 b1 ≤ P.hard 1

/-- **stagePrice** at the fresh stages `k ≤ i`. -/
structure FreshUpTo {B3 B2 B1 B0 : Type} [Fintype B2] [Fintype B1] [Fintype B0]
    (v : Visit4 B3 B2 B1 B0 H) (i : ℕ) (A F : ℕ → ℝ) (u : ℝ) : Prop where
  s2 : 2 ≤ i → ∀ b3, v.ok3 b3 = true → ∀ X : ℝ, 1 ≤ X →
    (𝔼 b2, R ^ v.d2 b3 b2 * (if v.ok2 b3 b2 then X else u)) ≤ A 2 * X + F 2 * u
  s1 : 1 ≤ i → ∀ b3 b2, v.ok3 b3 = true → v.ok2 b3 b2 = true → ∀ X : ℝ, 1 ≤ X →
    (𝔼 b1, R ^ v.d1 b3 b2 b1 * (if v.ok1 b3 b2 b1 then X else u)) ≤ A 1 * X + F 1 * u
  s0 : ∀ b3 b2 b1, v.ok3 b3 = true → v.ok2 b3 b2 = true → v.ok1 b3 b2 b1 = true →
    ∀ X : ℝ, 1 ≤ X →
    (𝔼 b0, R ^ v.d0 b3 b2 b1 b0 * (if v.ok0 b3 b2 b1 b0 then X else u)) ≤ A 0 * X + F 0 * u

/-- The interface of a shared paid visit at stratum `i`. -/
def SharedVisit (P : Phys) (p : Plan H Ω) (a : BitVec 256) (i : ℕ) (w : Width) (u : ℚ) : Prop :=
  ∃ (B3 B2 B1 B0 : Type) (_ : Fintype B3) (_ : Fintype B2) (_ : Fintype B1) (_ : Fintype B0)
    (_ : Nonempty B3) (_ : Nonempty B2) (_ : Nonempty B1) (_ : Nonempty B0)
    (e : Ω ≃ B3 × B2 × B1 × B0) (v : Visit4 B3 B2 B1 B0 H),
    (∀ x, p.play a x = v.attempt (e x)) ∧ Replayed P v i ∧
      FreshUpTo v i (freshA P w) (freshF P w) u

omit [Fintype Ω] [Nonempty Ω] in
theorem priced_shared {P : Phys} (hP : P.Valid) {B3 B2 B1 B0 : Type} [Fintype B3] [Fintype B2]
    [Fintype B1] [Fintype B0] [Nonempty B3] [Nonempty B2] [Nonempty B1] [Nonempty B0]
    {v : Visit4 B3 B2 B1 B0 H} {i : ℕ} (hi : i < 3) {w : Width} {u : ℝ}
    (rp : Replayed P v i) (fr : FreshUpTo v i (freshA P w) (freshF P w) u) :
    v.Priced (sharedA P i w) (sharedF P i w) u := by
  constructor
  · intro X hX
    simp only [sharedA, sharedF, if_pos hi]
    exact replay_price _ _ (fun b => (rp.r3 hi b).1) (fun b => (rp.r3 hi b).2) (pow_le_H hP 3)
      (zero_le_one.trans hX)
  · intro b3 o3 X hX
    by_cases h : i < 2
    · simp only [sharedA, sharedF, if_pos h]
      exact replay_price _ _ (fun b => (rp.r2 h b3 b o3).1) (fun b => (rp.r2 h b3 b o3).2)
        (pow_le_H hP 2) (zero_le_one.trans hX)
    · simp only [sharedA, sharedF, if_neg h]
      exact fr.s2 (by omega) b3 o3 X hX
  · intro b3 b2 o3 o2 X hX
    by_cases h : i < 1
    · simp only [sharedA, sharedF, if_pos h]
      exact replay_price _ _ (fun b => (rp.r1 h b3 b2 b o3 o2).1)
        (fun b => (rp.r1 h b3 b2 b o3 o2).2) (pow_le_H hP 1) (zero_le_one.trans hX)
    · simp only [sharedA, sharedF, if_neg h]
      exact fr.s1 (by omega) b3 b2 o3 o2 X hX
  · intro b3 b2 b1 o3 o2 o1 X hX
    have h : ¬ i < 0 := by omega
    simp only [sharedA, sharedF, if_neg h]
    exact fr.s0 b3 b2 b1 o3 o2 o1 X hX

omit [Nonempty Ω] in
/-- **paidPrice for a fresh visit.** -/
theorem fresh_price {P : Phys} (hP : P.Valid) (p : Plan H Ω) {j : ℕ} (hj : j < 26)
    {a : BitVec 256} {w : Width} (hv : FreshVisit P p a w (P.Uq (j+1))) :
    p.cost (P.Uq (j+1)) a ≤ (P.Y 3 (P.S.z w.row) (P.Uq (j+1)) : ℝ) := by
  obtain ⟨B3, B2, B1, B0, _, _, _, _, _, _, _, _, e, v, hplay, hpr⟩ := hv
  have c : ∀ k < 3, 1 ≤ chain (freshA P w) (freshF P w) (P.S.z 7) (P.Uq (j+1)) k := by
    intro k hk
    rw [chain_fresh]
    exact_mod_cast Yone_w hP hj w hk
  calc
    p.cost (P.Uq (j+1)) a = 𝔼 x, (v.attempt (e x)).pay (fun _ => (P.Uq (j+1) : ℝ)) :=
      Finset.expect_congr rfl fun x _ => by rw [hplay]
    _ = 𝔼 q, (v.attempt q).pay (fun _ => (P.Uq (j+1) : ℝ)) :=
      ex_equiv e (fun q => (v.attempt q).pay (fun _ => (P.Uq (j+1) : ℝ)))
    _ ≤ chain (freshA P w) (freshF P w) (P.S.z 7) (P.Uq (j+1)) 3 :=
      v.compose hpr (pow_le_z7 hP) (by exact_mod_cast hP.z7) (c 0 (by decide)) (c 1 (by decide))
        (c 2 (by decide))
    _ = _ := chain_fresh P w _ 3

omit [Nonempty Ω] in
/-- **paidPrice for a shared visit.** -/
theorem shared_price {P : Phys} (hP : P.Valid) (p : Plan H Ω) {j : ℕ} (hj : j < 26)
    {a : BitVec 256} {i : ℕ} (hi : i < 3) {w : Width} (hv : SharedVisit P p a i w (P.Uq (j+1))) :
    p.cost (P.Uq (j+1)) a ≤ ((P.tailH i * P.Y i (P.S.z w.row) (P.Uq (j+1)) : ℚ) : ℝ) := by
  obtain ⟨B3, B2, B1, B0, _, _, _, _, _, _, _, _, e, v, hplay, rp, fr⟩ := hv
  set u := P.Uq (j+1)
  have one : ∀ k ≤ 2, 1 ≤ chain (sharedA P i w) (sharedF P i w) (P.S.z 7) u k := by
    intro k hk
    induction k with
    | zero =>
      rw [chain_low P i w u 0 (by omega), chain_fresh]
      exact_mod_cast Yone_w hP hj w (by decide : 0 < 3)
    | succ k ih =>
      by_cases h : i < k+1
      · rw [chain_high P i w u k h]
        exact one_le_mul_of_one_le_of_one_le (H_ge_one hP _) (ih (by omega))
      · rw [chain_low P i w u (k+1) (by omega), chain_fresh]
        exact_mod_cast Yone_w hP hj w (by omega : k+1 < 3)
  have val : chain (sharedA P i w) (sharedF P i w) (P.S.z 7) u 3 =
      ((P.tailH i * P.Y i (P.S.z w.row) u : ℚ) : ℝ) := by
    interval_cases i
    · rw [chain_high P 0 w u 2 (by decide), chain_high P 0 w u 1 (by decide),
        chain_high P 0 w u 0 (by decide), chain_low P 0 w u 0 le_rfl, chain_fresh]
      simp only [Phys.tailH]; push_cast; ring
    · rw [chain_high P 1 w u 2 (by decide), chain_high P 1 w u 1 (by decide),
        chain_low P 1 w u 1 le_rfl, chain_fresh]
      simp only [Phys.tailH]; push_cast; ring
    · rw [chain_high P 2 w u 2 (by decide), chain_low P 2 w u 2 le_rfl, chain_fresh]
      simp only [Phys.tailH]; push_cast; ring
  calc
    p.cost u a = 𝔼 x, (v.attempt (e x)).pay (fun _ => (u : ℝ)) :=
      Finset.expect_congr rfl fun x _ => by rw [hplay]
    _ = 𝔼 q, (v.attempt q).pay (fun _ => (u : ℝ)) :=
      ex_equiv e (fun q => (v.attempt q).pay (fun _ => (u : ℝ)))
    _ ≤ chain (sharedA P i w) (sharedF P i w) (P.S.z 7) u 3 :=
      v.compose (priced_shared hP hi rp fr) (pow_le_z7 hP) (by exact_mod_cast hP.z7)
        (one 0 (by decide)) (one 1 (by decide)) (one 2 (by decide))
    _ = _ := val

/-- **The frame law from the interfaces**: selector, fresh and shared visits. -/
theorem law_of_visits {P : Phys} (hP : P.Valid) (p : Plan H Ω) {j : ℕ} (hj : j < 26)
    (sel : Selector P p j)
    (hf : ∀ a w, p.kind a = .fresh w → FreshVisit P p a w (P.Uq (j+1)))
    (hs : ∀ a i w, p.kind a = .shared i w → SharedVisit P p a i w (P.Uq (j+1))) :
    P.Law p.frame j :=
  Plan.law hP p hj sel ⟨fun a w e => fresh_price hP p hj (hf a w e),
    fun a i w e => shared_price hP p hj (sel.range a i w e) (hs a i w e)⟩

/-- **The run budget from the interfaces** at every level. -/
theorem remaining_of_visits {P : Phys} (hP : P.Valid) (plans : ℕ → ℕ → H → Plan H Ω)
    (sel : ∀ n j h, j < 26 → Selector P (plans n j h) j)
    (hf : ∀ n j h, j < 26 → ∀ a w, (plans n j h).kind a = .fresh w →
      FreshVisit P (plans n j h) a w (P.Uq (j+1)))
    (hs : ∀ n j h, j < 26 → ∀ a i w, (plans n j h).kind a = .shared i w →
      SharedVisit P (plans n j h) a i w (P.Uq (j+1)))
    (n : ℕ) (h : H) :
    R * run (fun n j h => (plans n j h).frame) n 0 h ≤
      R ^ (Alt131.BUDGET_SIGN - (P.S.ws.getD 0 (0,0,0,1,0)).1) :=
  Phys.remaining hP _ (fun n j h hj =>
    law_of_visits hP (plans n j h) hj (sel n j h hj) (hf n j h hj) (hs n j h hj)) n h

#print axioms fresh_price
#print axioms shared_price
#print axioms law_of_visits
#print axioms remaining_of_visits

end
end Uniform2752.PhysPlan
