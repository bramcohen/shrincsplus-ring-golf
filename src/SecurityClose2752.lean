import Assembly2752Limits
import Uniform2752LocalFourHM1Fold
import Uniform2752FinalPProductRankSlicesAll

/-! Assembly of the completeness, low bill and security goals for the fixed images.
The inputs are the interfaces C, M and X of LeanRemaining2752.md. -/

namespace Alias29.U2752
set_option autoImplicit false

section Completeness
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist
open Alias29.Contest

/-- Delete honest failures using the direct joint tail. The separate compression
budgets and the signing termination certificate are not premises. -/
theorem images2752_complete {A Salt Body : Type}
    {plan : Keygen.Plan A} {b : Keygen.Budget}
    (fits : b.bound < CYCLE_LIMIT)
    (path : ∀ sk, Keygen.Local images2752 b plan sk)
    {fuel slots : ℕ}
    (wire : Issued.Wire images2752.sizes.signature Salt Body)
    (query : Message → Salt → Query)
    (accepts : Hash → Message → PublicKey → Body → BitVec 256 → Prop)
    (issue : ∀ (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey),
      (evalWithAnswerFn h (images2752.run .keygen sk)).output = some pk →
      Issued.Signing images2752 wire h sk m (query m) (accepts h m pk) fuel slots)
    (verify : ∀ h m pk, Issued.Verify images2752 wire h m pk (query m) (accepts h m pk))
    (lost : SecretKey → OracleComp HashSpec Bool) (eK eT : ENNReal)
    (key : ∀ sk, Pr[fun b => b = true | withRandomOracle (lost sk)] ≤ eK)
    (tail : ∀ sk m, Pr[fun r => r.1 = false ∧ r.2.output = none |
      withRandomOracle (CostBound.joint (lost sk) (images2752.run .sign (sk,m)))] ≤ eT)
    (budget : eK + 2^256 * eT ≤ FAILURE) : images2752.Completeness := by
  have total := (Keygen.total_and_terminates path fits).1
  have cycles := (Verifier.LayerBudget.limits_proved Keygen.Image2752.image SignerLog.image).1
  have room : 502029 < CYCLE_LIMIT := by decide +kernel
  have agree := Issued.verify_sign wire query accepts issue verify cycles room
  exact images2752.completeness_of_lost_key_run lost eK eT total agree key tail budget

end Completeness

open _root_.Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Ordinary2754.Triple.Repair.Lag.Physical

/-- Apply the fold allocation with the submission's scale. The retained fee is outside F. -/
theorem images2752_low_bill {F J L : ℚ}
    (retain : (∑ i : Fin 26, Ordinary2754.retainedAt i) ≤ F + 123/1000)
    (joint : totalCost exactRows ≤ J) (late : lateSum ≤ L)
    (hF : F ≤ 1432) (hJ : J ≤ 4271/2) (hL : L ≤ 1144) :
    10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375 :=
  hM1_of_fold
    ({ scale := 5713/4002, pad := 0, budget := 0, linCap := 0, heavyCap := 0 } : Ledger2752.Sheet)
    rfl retain joint late hF hJ hL

/-- The 75 pair tick bound, joint retain and pooled late cap in ledger units. -/
theorem images2752_low_bill_of_ticks
    (retain : (∑ i : Fin 26, Ordinary2754.retainedAt i) ≤ 102328/100 + 123/1000)
    (joint : 2^20 * totalCost exactRows ≤ 2224520771) (late : lateSum ≤ 1144) :
    10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375 := by
  have hj : totalCost exactRows ≤ 2224520771 / 2^20 :=
    (le_div_iff₀ (by norm_num : (0 : ℚ) < 2^20)).mpr (by rw [mul_comm]; exact joint)
  exact images2752_low_bill (F := 102328/100) retain hj late (by norm_num) (by norm_num) le_rfl

/-- The rank slices discharge the rank instance. Four physical inputs remain. -/
theorem images2752_security
    (R : ∀ (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ),
      380724 ≤ Q → Q - 2 ≤ 2^127 → Reader2752 a Q)
    (hM1 : 10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375)
    (hH1 : 10^6 * largeBill coreHeavy ≤ 71358/100)
    (hkg : ∀ h sk, 380724 ≤ _root_.Alias29.Contest.calls h
      (_root_.Alias29.Contest.machinePrograms images2752 .keygen sk)) :
    images2752.Security :=
  Narrow.security_images2752_rankStep R hM1 hH1 hkg

end Alias29.U2752
