import SecurityClose2752
import SignLogImage2752
import Uniform2752RunDomain
import Uniform2752SecurityImagesRootCost
import Uniform2752FinalPProductRootCostV5N
import Uniform2752ReaderLog

/-! The failure-log submission `SignerLog.sub` as the signer target (referee ruling of 29 Dec,
option (b)): its admission and size facts and the `SecurityClose2752` wrappers on it. The old
`images2752` and every module about it are unchanged.

* `sub_signature` (2752), `sub_bytes` (2856 + 72984 + 114992 = 190832), `sub_admission`,
  `sub_cycle_limit`: the `Images2752` facts with `SignerLog.bytes`, `SignerLog.size_lt_limit`.
* `sub_complete`: `images2752_complete` on `sub`. Its inputs (`Keygen.Local sub`, the issued
  signing and verification facts, the lost-key and tail bounds) are about `sub`'s own runs.
* The reader is `Strong2754P.LogReader` of `Uniform2752ReaderLog` (`logWin`, `logDomain :=
  Bank.book ∪ InstallGame.domain (machinePrograms sub) a`): `Reader2752`'s fields with
  `hDm : logDomain a ⊆ Dm` and `top` at `logWin a Q`.
* `security_signLog`, `security_signLog_rootCostV`, `security_signLog_rankStep`: `sub.Security`
  from `R : ∀ a Q, 380724 ≤ Q → Q − 2 ≤ 2^127 → LogReader a Q`, the 99 targets (or `RootCostV`
  on the chosen cells, or the chosen narrow root costs), `hM1`, `hH1` and the keygen floor `hkg`
  of `sub`.
* `sub_security`: the `images2752_security` form on `sub`.

Named inputs: the hypotheses of the `images2752` versions with `sub` in place of `images2752`
(`R`, `hM1`, `hH1`, `hkg`, and the completeness inputs). They are jointly satisfiable exactly
when the `images2752` ones are for the new sign image: `sub` differs from `images2752` only in
the sign image (`SignerLog.key_same`, `SignerLog.verify_same`, `SignerLog.sizes_same`), so
`hkg` is the same statement about the same keygen image, and `hM1`, `hH1` do not mention the
submission. -/

namespace Alias29.U2752.SignerLog
open ShrincsGolf ShrincsGolf.Riscv
set_option autoImplicit false

theorem sub_signature : sub.sizes.signature = 2752 := rfl

private theorem add_sizes (k s v : ℕ)
    (hk : k = 2856) (hs : s = 72984) (hv : v = 114992) :
    k + s + v = 190832 := by rw [hk, hs, hv]

theorem sub_bytes :
    (sub.image .keygen).byteSize + (sub.image .sign).byteSize +
    (sub.image .verify).byteSize = 190832 :=
  add_sizes (sub.image .keygen).byteSize (sub.image .sign).byteSize
    (sub.image .verify).byteSize Keygen.Image2752.lengths.2.1 SignerLog.bytes Verifier.facts.1

theorem sub_admission : sub.Admission :=
  (admission_iff _ _ _).mpr
    ⟨Keygen.Image2752.valid.1, SignerLog.size_lt_limit, Verifier.valid.1⟩

theorem sub_cycle_limit :
    cycleBound ≤ sub.sizes.signature * VERIFICATION_CYCLES_PER_BYTE :=
  verification.2.2.2.1

#print axioms sub_signature
#print axioms sub_bytes
#print axioms sub_admission
#print axioms sub_cycle_limit

section Completeness
open OracleComp OracleComp.EvalDist
open Alias29.Contest

/-- `images2752_complete` on the failure-log submission. -/
theorem sub_complete {A Salt Body : Type}
    {plan : Keygen.Plan A} {b : Keygen.Budget}
    (fits : b.bound < CYCLE_LIMIT)
    (path : ∀ sk, Keygen.Local sub b plan sk)
    {fuel slots : ℕ}
    (wire : Issued.Wire sub.sizes.signature Salt Body)
    (query : Message → Salt → Query)
    (accepts : Hash → Message → PublicKey → Body → BitVec 256 → Prop)
    (issue : ∀ (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey),
      (evalWithAnswerFn h (sub.run .keygen sk)).output = some pk →
      Issued.Signing sub wire h sk m (query m) (accepts h m pk) fuel slots)
    (verify : ∀ h m pk, Issued.Verify sub wire h m pk (query m) (accepts h m pk))
    (lost : SecretKey → OracleComp HashSpec Bool) (eK eT : ENNReal)
    (key : ∀ sk, Pr[fun b => b = true | withRandomOracle (lost sk)] ≤ eK)
    (tail : ∀ sk m, Pr[fun r => r.1 = false ∧ r.2.output = none |
      withRandomOracle (CostBound.joint (lost sk) (sub.run .sign (sk,m)))] ≤ eT)
    (budget : eK + 2^256 * eT ≤ FAILURE) : sub.Completeness := by
  have total := (Keygen.total_and_terminates path fits).1
  have cycles := (Verifier.LayerBudget.limits_proved Keygen.Image2752.image SignerLog.image).1
  have room : 502029 < CYCLE_LIMIT := by decide +kernel
  have agree := Issued.verify_sign wire query accepts issue verify cycles room
  exact sub.completeness_of_lost_key_run lost eK eT total agree key tail budget

#print axioms sub_complete
end Completeness

end Alias29.U2752.SignerLog

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Ticket Place)
open CellChoice.Build
open KeyTail
open Distinct Reentry Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Final2754P.Interval
open Draw2754P.FundedOffPoint

/-- **`SignerLog.sub.Security`**: `security_images2752` on the failure-log submission. -/
theorem security_signLog
    (R : ∀ (a : ShrincsGolf.Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ), 380724 ≤ Q → Q - 2 ≤ 2^127 →
      LogReader a Q)
    (hT : ∀ k i, _root_.Uniform2754.ChainDetailed.Product.Columns.chosen k i →
      Reentry.ScalarCell.TBounds k i (Targets.tgt33 k i).1 (Targets.tgt33 k i).2.1 (Targets.tgt33 k i).2.2)
    (hM1 : 10^6 * (5713/4002 : ℚ) * Reentry.tableCost repairRate ≤ 10375)
    (hH1 : 10^6 * largeBill coreHeavy ≤ 71358/100)
    (hkg : ∀ h sk, 380724 ≤ _root_.Alias29.Contest.calls h
      (_root_.Alias29.Contest.machinePrograms _root_.Alias29.U2752.SignerLog.sub .keygen sk)) :
    _root_.Alias29.U2752.SignerLog.sub.Security := by
  have zero : ∀ (a : ShrincsGolf.Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ),
      Q < 380724 → logWin a Q = 0 := by
    intro a Q hQ
    have h0 := _root_.Alias29.Contest.security_below_keygen_of
      (_root_.Alias29.Contest.machinePrograms _root_.Alias29.U2752.SignerLog.sub) 380724 hkg a Q hQ
    rw [_root_.Alias29.Contest.machine_experiment] at h0
    exact h0
  refine _root_.Uniform2752.Leaf221Glue.security_of_leaf _root_.Alias29.U2752.SignerLog.sub logWin
    (fun _ _ _ => le_rfl) ?_ ?_
  · intro a Q h3 hhi
    by_cases hs : Q < 380724
    · rw [zero a Q hs]; exact bot_le
    let r := R a Q (not_lt.mp hs) hhi
    have := security_2752_targets r.Ut r.Us r.Ub r.Uo r.coin r.v r.adv Q r.amount (logWin a Q)
      r.ft r.fs r.fb r.fo hT hM1 hH1 h3 hhi r.cmp r.top
    refine this.trans (le_of_eq ?_)
    congr 1
  · intro a Q _ h3
    exact (le_of_eq (zero a Q (by omega))).trans bot_le

#print axioms security_signLog

/-- `security_signLog` from `RootCostV` on the chosen cells. -/
theorem security_signLog_rootCostV
    (R : ∀ (a : ShrincsGolf.Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ), 380724 ≤ Q → Q - 2 ≤ 2^127 →
      LogReader a Q)
    (rc : ∀ k i, _root_.Uniform2754.ChainDetailed.Product.Columns.chosen k i →
      _root_.Uniform2754.ChainDetailed.Product.Columns.RootCostV k i)
    (hM1 : 10^6 * (5713/4002 : ℚ) * Reentry.tableCost repairRate ≤ 10375)
    (hH1 : 10^6 * largeBill coreHeavy ≤ 71358/100)
    (hkg : ∀ h sk, 380724 ≤ _root_.Alias29.Contest.calls h
      (_root_.Alias29.Contest.machinePrograms _root_.Alias29.U2752.SignerLog.sub .keygen sk)) :
    _root_.Alias29.U2752.SignerLog.sub.Security :=
  security_signLog R (_root_.Uniform2754.ChainDetailed.Product.Columns.tbounds_of_rootCostV rc)
    hM1 hH1 hkg

/-- `security_signLog` with the chosen narrow root costs (`StepsR.Narrow.rootCostV_chosen`). -/
theorem security_signLog_rankStep
    (R : ∀ (a : ShrincsGolf.Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ), 380724 ≤ Q → Q - 2 ≤ 2^127 →
      LogReader a Q)
    (hM1 : 10^6 * (5713/4002 : ℚ) * Reentry.tableCost repairRate ≤ 10375)
    (hH1 : 10^6 * largeBill coreHeavy ≤ 71358/100)
    (hkg : ∀ h sk, 380724 ≤ _root_.Alias29.Contest.calls h
      (_root_.Alias29.Contest.machinePrograms _root_.Alias29.U2752.SignerLog.sub .keygen sk)) :
    _root_.Alias29.U2752.SignerLog.sub.Security :=
  security_signLog_rootCostV R
    _root_.Uniform2754.ChainDetailed.Product.StepsR.Narrow.rootCostV_chosen hM1 hH1 hkg

#print axioms security_signLog_rootCostV
#print axioms security_signLog_rankStep
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P

namespace Alias29.U2752.SignerLog
open _root_.Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Ordinary2754.Triple.Repair.Lag.Physical

/-- `images2752_security` on the failure-log submission. -/
theorem sub_security
    (R : ∀ (a : ShrincsGolf.Adversary sub.sizes) (Q : ℕ),
      380724 ≤ Q → Q - 2 ≤ 2^127 → LogReader a Q)
    (hM1 : 10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375)
    (hH1 : 10^6 * largeBill coreHeavy ≤ 71358/100)
    (hkg : ∀ h sk, 380724 ≤ _root_.Alias29.Contest.calls h
      (_root_.Alias29.Contest.machinePrograms sub .keygen sk)) :
    sub.Security :=
  security_signLog_rankStep R hM1 hH1 hkg

#print axioms sub_security
end Alias29.U2752.SignerLog
