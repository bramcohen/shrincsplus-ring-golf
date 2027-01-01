import SignLogComplete2752
import SignLogMarkTail2752
import SignLogOwnerPhysicalRows2752

/-! `images2752_complete_tie` with the tail from `TargetStages.tail`
(`SignLogMarkTail2752`): the per-message tail at `1/2^395` for `KeygenTie.plan.lost`, from the
row facts `HasRows sk m μ` at every root mark and the cover `ActualCover sk m`.

Named inputs: those of `images2752_complete_tie` with `tail` replaced by `rows` and `work`
(the hypotheses of `TargetStages.tail`). Satisfiable together exactly when those are. -/

set_option autoImplicit false

namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist
open Alias29.Contest
open Uniform2752.Top

/-- `images2752.Completeness` from the keygen ties, the issued facts, the key-event inputs and
the row and cover facts of the target stages. -/
theorem images2752_complete_rows {Salt Body : Type} {b : Keygen.Budget}
    (fits : b.bound < CYCLE_LIMIT)
    (T : ∀ sk, KeygenTie.Tie sk)
    (hm : ∀ sk, (T sk).mL + ((T sk).mP + ((T sk).mK + (T sk).mR)) ≤
      130 * ((T sk).BL + (T sk).BP + (T sk).BR) + ((T sk).XL + (T sk).XP + (T sk).XR + (T sk).XK))
    (hb : ∀ sk, KeygenTie.budgetOf (T sk) = b)
    {fuel slots : ℕ}
    (wire : Issued.Wire images2752.sizes.signature Salt Body)
    (query : Message → Salt → Query)
    (accepts : Hash → Message → PublicKey → Body → BitVec 256 → Prop)
    (issue : ∀ (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey),
      (evalWithAnswerFn h (images2752.run .keygen sk)).output = some pk →
      Issued.Signing images2752 wire h sk m (query m) (accepts h m pk) fuel slots)
    (verify : ∀ h m pk, Issued.Verify images2752 wire h m pk (query m) (accepts h m pk))
    (D : SecretKey → Finset Query)
    (covers : ∀ sk, footprint (liftM (KeygenTie.plan.lost sk) : OracleComp World Bool) ⊆ D sk)
    (x : ∀ sk, ∀ j : Site, Draw (D sk → BitVec 256) j)
    (onMiss : ∀ sk g, evalWithAnswerFn (extend (D sk) ∅ g) (KeygenTie.plan.tree sk) = none →
      EmptyRoot (x sk) g)
    (rows : ∀ sk m μ, SignerLog.Scan.TargetStages.HasRows sk m μ)
    (work : ∀ sk m, SignerLog.Scan.TargetStages.ActualCover sk m) :
    images2752.Completeness :=
  images2752_complete_tie fits T hm hb wire query accepts issue verify D covers x onMiss
    (SignerLog.Scan.TargetStages.tail rows work)

/-- Completeness from the installed capped signer and physical owner rows. -/
theorem images2752_complete_capped : images2752.Completeness :=
  completeOfCappedRows SignerLog.CapIssue.installedStatement
    (InstalledRows.rows_of_returned
      (fun sk m g p pair => (LogCap.BootProof.topAgreement sk m g p pair).returned)
      InstalledRows.physicalOwners)

#print axioms images2752_complete_capped
#print axioms images2752_complete_rows
end Alias29.U2752
