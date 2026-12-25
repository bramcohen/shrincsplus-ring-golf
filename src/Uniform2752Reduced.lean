import Uniform2752Residues
import Uniform2752JoinTails

/-! Uniform2752.Residues, continued: the reduced-label failure bound at every depth of the three
2,752 lower trees. Replaces the 2,753 list `reduced_pair{t}_{k}_{e}` (hard-coded `l m n T e`) by one
theorem over `Uniform2752.JoinTails.{widths, moduli, exponent}` (all on main) and the main theorem
`Uniform2752.JoinTails.pair_bound`. Valid for the 24 pairs `(i, d)`; no 2,753 tuple is used. -/
open Finset BigOperators ShrincsGolfCandidate.Match
open Uniform2752.Clash Uniform2752.JoinTails
namespace Uniform2752.Residues
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

/-- Match-count shortage on reduced labels `residue 131 * 2^l` mod `m`, `n` addresses per side. -/
def Failed (l m n T : ℕ) (hm : 0 < m) :=
  pr (fun v : (Fin n → Fin (2^64) × Fin (2^l)) × (Fin n → Fin (2^64) × Fin (2^l)) =>
    cnt (matchLabel (2^64) l m hm ∘ v.1) (matchLabel (2^64) l m hm ∘ v.2) < T)

theorem modulus_pos' : ∀ i : Fin 3, ∀ d : Fin 8, 0 < (moduli i).get d := by decide

theorem width_le : ∀ i : Fin 3, ∀ d : Fin 8, (widths i).get d.succ ≤ 16000 := by decide +kernel

/-- The `transfer` ratio hypothesis for all 24 `(i, d)`; kernel evaluation of small closed Nat facts. -/
theorem ratio_ok {l : ℕ} (hl : l = 119 ∨ l = 120) (i : Fin 3) (d : Fin 8) :
    ((131 * 2 ^ l / (moduli i).get d + 1) * (2 ^ 64 / 131 + 1) * (moduli i).get d) * 2 ^ 40 ≤
      (2 ^ 40 + 1) * (2 ^ 64 * 2 ^ l) := by
  rcases hl with rfl | rfl
  · exact (by decide +kernel : ∀ i : Fin 3, ∀ d : Fin 8,
      ((131 * 2 ^ 119 / (moduli i).get d + 1) * (2 ^ 64 / 131 + 1) * (moduli i).get d) * 2 ^ 40 ≤
        (2 ^ 40 + 1) * (2 ^ 64 * 2 ^ 119)) i d
  · exact (by decide +kernel : ∀ i : Fin 3, ∀ d : Fin 8,
      ((131 * 2 ^ 120 / (moduli i).get d + 1) * (2 ^ 64 / 131 + 1) * (moduli i).get d) * 2 ^ 40 ≤
        (2 ^ 40 + 1) * (2 ^ 64 * 2 ^ 120)) i d

/-- All 24 reduced pair bounds of the 2,752 trees (the 2,753 `reduced_pair*` theorems, in one). -/
theorem reduced_pair {l : ℕ} (hl : l = 119 ∨ l = 120) (i : Fin 3) (d : Fin 8) :
    Failed l ((moduli i).get d) ((widths i).get d.succ) ((widths i).get d.castSucc)
        (modulus_pos' i d) ≤ 4093 / 2 ^ (exponent i + 12) :=
  transfer (l := l) (modulus_pos' i d) (width_le i d) (ratio_ok hl i d) (pair_bound i d)

/-- Union over at most 255 priced sites: the reduced bound times `255`. -/
theorem sites_reduced_le {Ω : Type} [Fintype Ω] (i : Fin 3) (sites : Finset Site)
    (bad : (j : sites) → Ω → Prop) (hb : ∀ j, pr (bad j) ≤ 4093 / 2 ^ (exponent i + 12)) :
    pr (fun ω => ∃ j, bad j ω) ≤ 255 * (4093 / 2 ^ (exponent i + 12)) := by
  have h := pr_exists univ bad _ fun j _ => hb j
  simp only [mem_univ, true_and, card_univ, Fintype.card_coe] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast (card_le_univ sites).trans_eq site_count

/-- The reduced rate fits the same budget as `Cover.priced_le`: `255 * 4093/2^(e+12) + 2^-87 <= 2^-(e-8)`. -/
theorem priced_reduced_le (i : Fin 3) :
    (255 * (4093 / 2 ^ (exponent i + 12)) + 1 / 2 ^ 87 : ℝ) ≤ 1 / 2 ^ (exponent i - 8) := by
  fin_cases i <;> norm_num [exponent]

#print axioms ratio_ok
#print axioms reduced_pair
#print axioms sites_reduced_le
#print axioms priced_reduced_le
end
end Uniform2752.Residues
