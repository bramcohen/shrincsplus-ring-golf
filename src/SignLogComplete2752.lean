import SecurityClose2752
import SignLogImage2752
import SignLogS11Installed2752
import Top2752KeygenTie
import Uniform2752KeyFailure
import HonestPointwise

/-! Completeness of the 2,752 submission with the failure-log signer (`images2752`, whose sign
image is `SignerLog.image` since the 29 Dec split; `SignerLog.sub_eq`), on the direct route of
`docs/reduction/SignLogTarget2752.md`: the keygen plan `KeygenTie.plan`, the key event
`KeygenTie.plan.lost` at `717/2^142 ≤ 2047/2^139` (`Plan.lost_bound`, `key_direct`), the
per-message tail at `1/2^395`, and `Submission.frames_only_budget`
(`2047/2^139 + 2^256 · 2^-395 = FAILURE`).

* `path_of_tie_log`: `KeygenTie.path_of_tie` for `images2752`. The `Tie` facts are about the
  keygen image only; the keygen initial state of `images2752` is that of the earlier submission
  (the two differ only in the sign image).
* `images2752_complete_log`: `images2752.Completeness` from `path`, the issued signing and
  verification facts, the `Plan.lost_bound` inputs (`D`, `covers`, `x`, `onMiss`) and `tail`.
* `images2752_complete_tie`: the same with `path` from one `Tie` per key at a common budget.

Named inputs, as stated: `fits`, `path` (or the ties `T`, `hm`, `hb`), `issue`, `verify`,
`D`, `covers`, `x`, `onMiss`, and `tail`, the referee's statement on `SignerLog.sub.run .sign`
(supplied by `TargetStages`, in progress). They are the inputs of `images2752_complete` and
`Plan.lost_bound` at fixed `lost`, `eK`, `eT`, so they are satisfiable together exactly when
those are; no new condition is added. -/

set_option autoImplicit false

namespace Alias29.U2752.KeygenTie
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Top (Leaf triples firstPass recover fullPass scanFull Outcome Half Tree)

variable {sk : SecretKey}

/-- `path_of_tie` for `images2752` (sign image `SignerLog.image`). -/
theorem path_of_tie_log (T : Tie sk)
    (hm : T.mL + (T.mP + (T.mK + T.mR)) ≤
      130 * (T.BL + T.BP + T.BR) + (T.XL + T.XP + T.XR + T.XK)) :
    Keygen.Local images2752 (budgetOf T) plan sk := by
  refine TopCall.keygen_local SignerLog.image Verifier.image sk plan.tree _ _ ?_
  intro u t inv lv
  show SimRun _ t (Option.map narrow <$> (Top.leaves sk >>= fun ls =>
    Option.map scanFull.pair <$> scanFull.run (triples ls))) _ _
  rw [map_bind]
  refine (SimRun.bind (T.leaves u t inv lv) (fun z ls c₁ hz _ => scan_part T hz.2.2)).conseq hm ?_
  rintro w x c ⟨z, ls, c₁, c₂, ⟨b1, y1, _⟩, _, ⟨b2, y2, tm, sv⟩, _, rfl⟩ _
  simp only [ExecCost.add]
  exact ⟨by omega, by omega, tm, sv⟩

#print axioms path_of_tie_log
end Alias29.U2752.KeygenTie

namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist
open Alias29.Contest
open Uniform2752.Top

open Alias29.Contest.SaltWire (Salt)

/-- The wire, oracle query and acceptance predicate shared by signing and verification. -/
noncomputable def issued_wire_and_accepts :
    Issued.Wire images2752.sizes.signature Salt Signer.IssueWire.Body ×
      (Message → Salt → Query) ×
      (Hash → Message → PublicKey → Signer.IssueWire.Body → BitVec 256 → Prop) :=
  ⟨Signer.IssueWire.wire, Issued.SplitSalt.ask, Signer.IssueWire.accepts⟩

/-- The installed signer uses the capped fifteen-slot issuance path. -/
theorem issued_signing_sound (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey)
    (key : (evalWithAnswerFn h (images2752.run .keygen sk)).output = some pk) :
    Issued.Signing images2752 issued_wire_and_accepts.1 h sk m
      (issued_wire_and_accepts.2.1 m) (issued_wire_and_accepts.2.2 h m pk) (2^25) 15 :=
  SignerLog.CapIssue.installedStatement h sk m pk key

/-- The same wire and acceptance predicate describe the installed verifier. -/
theorem issued_verify_sound (h : Hash) (m : Message) (pk : PublicKey) :
    Issued.Verify images2752 issued_wire_and_accepts.1 h m pk
      (issued_wire_and_accepts.2.1 m) (issued_wire_and_accepts.2.2 h m pk) :=
  Signer.IssueWire.verify h m pk

#print axioms issued_wire_and_accepts
#print axioms issued_signing_sound
#print axioms issued_verify_sound

/-- `images2752.Completeness` on the direct route: key event `KeygenTie.plan.lost` at
`2047/2^139`, tail `1/2^395`, `frames_only_budget`. -/
theorem images2752_complete_log {Salt Body : Type} {b : Keygen.Budget}
    (fits : b.bound < CYCLE_LIMIT)
    (path : ∀ sk, Keygen.Local images2752 b KeygenTie.plan sk)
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
    (tail : ∀ sk m, Pr[fun r => r.1 = false ∧ r.2.output = none |
      withRandomOracle (CostBound.joint (KeygenTie.plan.lost sk) (SignerLog.sub.run .sign (sk,m)))] ≤
        (1 : ENNReal) / 2^395) :
    images2752.Completeness :=
  images2752_complete fits path wire query accepts issue verify KeygenTie.plan.lost
    (2047 / 2^139) (1 / 2^395)
    (fun sk => (KeygenTie.plan.lost_bound sk (D sk) (covers sk) (x sk) (onMiss sk)).trans key_direct)
    tail Submission.frames_only_budget.le

/-- `images2752_complete_log` with `path` from one keygen tie per key at a common budget `b`. -/
theorem images2752_complete_tie {Salt Body : Type} {b : Keygen.Budget}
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
    (tail : ∀ sk m, Pr[fun r => r.1 = false ∧ r.2.output = none |
      withRandomOracle (CostBound.joint (KeygenTie.plan.lost sk) (SignerLog.sub.run .sign (sk,m)))] ≤
        (1 : ENNReal) / 2^395) :
    images2752.Completeness :=
  images2752_complete_log fits
    (fun sk => hb sk ▸ KeygenTie.path_of_tie_log (T sk) (hm sk))
    wire query accepts issue verify D covers x onMiss tail

#print axioms images2752_complete_log
#print axioms images2752_complete_tie
end Alias29.U2752
