import Uniform2754ChainWarmProofTraceShadowRate
import Uniform2754ChainWarmProofTraceShadowGuards
import Uniform2754ChainWarmProofTraceShadowWeight

namespace WarmCore.Intake.Shadow
open Proposal
set_option exponentiation.threshold 2048

/-- An exact decoded weight per time, row, output slot and input pair. -/
structure Rates where
  get : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ
  pos : ∀ n l j u t, 0 ≤ get n l j u t

def Rates.rows (B : Rates) (N : ℕ) (ρ : ℕ → ℚ) (hr : ∀ n, 1 ≤ ρ n)
    (n : ℕ) (z : Cell) : Row Cell Cell.size z :=
  transition Cell.mk (fun _ _ _ _ _ _ _ => rfl) N (z.k+z.i) z.g z.c z.G z.C
    (x := z) (size := Cell.size) rfl (hr n) (B.get n (z.k+z.i) z.index)
    (B.pos _ _ _)

def Rates.Covers (B : Rates) (D : ℕ → Cube) : Prop :=
  ∀ n < 6, ∀ l ≤ 9, ∀ j < width l, ∀ u ≤ l, ∀ t ≤ u,
    slotRate l j (D n l) u t ≤ cubeFactor * B.get n l j u t

theorem Rates.compare {B : Rates} {D : ℕ → Cube} (h : B.Covers D)
    (N : ℕ) (ρ : ℕ → ℚ) (hr : ∀ n, 1 ≤ ρ n) (n : ℕ) (hn : n < 6) (z : Cell) :
    (machineRow N ρ hr (shortCube D) n z).CubeBound (B.rows N ρ hr n z) := by
  apply transition_bound
  intro u hu t ht
  by_cases hl : z.k+z.i ≤ 9
  · simp only [shortCube, if_pos hl]
    exact h n hn _ hl _ z.index_lt _ hu _ ht
  · have hz : slotRate (z.k+z.i) z.index (shortCube D n (z.k+z.i)) u t = 0 := by
      simp [slotRate, shortCube, hl, slotAmount, arm, amount]
    rw [hz]
    exact mul_nonneg cubeFactor_nonneg (B.pos _ _ _ _ _)

namespace Stream
variable {S : Stream} {D : ℕ → Cube} {B : Rates}

theorem Checked.exact_live (H : S.Checked D) {N : ℕ} (hq : S.q ≤ N) {L : ℚ}
    (hL : 1 < L) (hlate : L ≤ S.late) (k : ℕ) (hk : k ≤ S.q)
    (hB : B.Covers D) :
    (liveTotal (S.W 6) S.q k : ℚ) ≤ inflation L ^ 13 * cubeFactor ^ 7 *
      (liveRow S.q k).eval (fun z => evalK N S.p S.q z.size
        (formalRun (B.rows N S.ratio H.one_le) N S.seed 6 z)) := by
  rw [← eval_liveRow S k hk]
  have hp : 0 ≤ S.p := div_nonneg (sub_nonneg.mpr (by exact_mod_cast S.hu.le))
    (Nat.cast_nonneg _)
  apply (H.short.rounded hq).cube_gross hq S.p S.seed
    (Rates.compare hB N S.ratio H.one_le) hL hlate hp S.seed_nonneg (S.start_nonneg N)
  intro z
  exact le_mul_of_one_le_left (S.start_nonneg N z)
    (le_add_of_nonneg_right (div_nonneg zero_le_one (pow_nonneg (by decide) _)))

#print axioms Checked.exact_live

/-- A certificate on grouped coefficients gives all the live-count bounds.
The stored root digits are shared, so the seventh cube factor is slack. -/
theorem Checked.grouped_live (H : S.Checked D) {N : ℕ} (hq : S.q ≤ N) {L : ℚ}
    (hL : 1 < L) (hlate : L ≤ S.late) (k : ℕ) (hk : k ≤ S.q)
    (hB : B.Covers D) {κ : Type} [DecidableEq κ]
    {I : ℕ → Finset (Cell × ℕ)} {C : ℕ → Finset κ}
    {cls : ℕ → Cell × ℕ → κ} {A : ℕ → κ → ℚ}
    {P : ℕ → Cell × ℕ → Cell × ℕ → ℚ} {M : ℕ → κ → κ → ℚ}
    (run : ClassRun 6 I C cls P M
      (fun n => atDegree Cell.size (formalRun (B.rows N S.ratio H.one_le) N S.seed n)) A)
    (supp : Supports Cell.size N (formalRun (B.rows N S.ratio H.one_le) N S.seed 6) (I 6))
    (cap : ∀ x ∈ I 6, x.2 ≤ N) (degree live : κ → ℕ)
    (hdeg : ∀ x ∈ I 6, degree (cls 6 x) = x.2)
    (hlive : ∀ x ∈ I 6, live (cls 6 x) = x.1.k) :
    (liveTotal (S.W 6) S.q k : ℚ) ≤ inflation L ^ 13 * cubeFactor ^ 7 *
      (S.p^S.q * ∑ c ∈ (C 6).filter (fun c => live c = k),
        A 6 c * (S.q.descFactorial (degree c) : ℚ)) := by
  have hp : 0 ≤ S.p := div_nonneg (sub_nonneg.mpr (by exact_mod_cast S.hu.le))
    (Nat.cast_nonneg _)
  exact (H.exact_live hq hL hlate k hk hB).trans
    (mul_le_mul_of_nonneg_left
      (class_live supp hq hp cap (run.cover 6 le_rfl)
        (formalRun_nonneg _ _ S.seed_nonneg 6) (run.dominates 6 le_rfl) degree live k hdeg hlive)
      (mul_nonneg (pow_nonneg (inflation_nonneg hL) _) (pow_nonneg cubeFactor_nonneg _)))

#print axioms Checked.grouped_live
end Stream
end WarmCore.Intake.Shadow
