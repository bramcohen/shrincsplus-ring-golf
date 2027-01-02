import SignAdaptiveMoment
import Top2752KeygenTieFull

/-! # `CERT.3` compression-budget assembly (`CERT.3.1.1`, `CERT.3.1.2`, `CERT.3.ASM`)

Glues the unconditionally proved keygen tie (`Top2752KeygenTieFull`, `CERT.2.1` / `CERT.3.1`)
to the signing adaptive moment (`CERT.3.2.ASM`) via `images2752_compressionBudgets_iff`:
* `keygen_local_path` (`CERT.3.1.1`): unconditional (0 open premises).
* `keygen_price_le_2_16` (`CERT.3.1.2`): unconditional (0 open premises).
* `images2752_compressionBudgets` (`CERT.3.ASM`): takes only `sign_price_le_2_16` (`CERT.3.2.ASM`,
  owned by `neon-1`) as its sole premise.
-/
namespace Alias29.U2752
open ShrincsGolf OracleComp
open Alias29.Contest
open scoped BigOperators
set_option autoImplicit false
noncomputable section

/-- `CERT.3.1.1`: every secret key has a local keygen path within `CYCLE_LIMIT`.
Unconditional (0 open premises). -/
theorem keygen_local_path (sk : SecretKey) :
    ∃ (b : Keygen.Budget) (d : Keygen.Plan Keygen.RootPackets.Pair),
      b.bound < CYCLE_LIMIT ∧ Keygen.Local images2752 b d sk :=
  ⟨KeygenTie.budgetOf (KeygenTie.tie sk), KeygenTie.plan,
    KeygenTie.tie_fits sk,
    KeygenTie.path_of_tie_at (KeygenTie.tie sk) rfl (KeygenTie.tie_hm sk)⟩

/-- `CERT.3.1.2`: adaptive keygen compression price is at most `2 ^ 16` for every secret key.
Unconditional (0 open premises). -/
theorem keygen_price_le_2_16 (sk : SecretKey) :
    Adaptive.price (blockRate BUDGET_KEYGEN) (images2752.run .keygen sk) (fun _ _ => 1) ∅ ≤
      (2 : ℝ) ^ 16 := by
  have h := KeygenTie.moment_2752 sk
  rw [Submission.keygenMoment_adaptive, price_le_iff] at h
  exact h

/-- `CERT.3.ASM`: `images2752.CompressionBudgets`, taking only `CERT.3.2.ASM`
(`∀ sk : SecretKey, (𝔼 m, images2752.signPrice sk m) ≤ (2 : ℝ) ^ 16`, owned by `neon-1`)
as its sole premise. -/
theorem images2752_compressionBudgets
    (sign_price_le_2_16 : ∀ sk : SecretKey, (𝔼 m, images2752.signPrice sk m) ≤ (2 : ℝ) ^ 16) :
    images2752.CompressionBudgets :=
  images2752_compressionBudgets_iff.mpr ⟨keygen_price_le_2_16, sign_price_le_2_16⟩

#print axioms keygen_local_path
#print axioms keygen_price_le_2_16
#print axioms images2752_compressionBudgets
end
end Alias29.U2752
