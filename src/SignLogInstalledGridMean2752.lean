import SignLogInstalledGridPair2752
import Alias29ColumnDice
import Uniform2752ReaderLogAssembly

/-! From the capped installed trial, with its all-message failure test,
to the price on a paired reader population. Physical inputs are explicit.
See docs/reduction/SignLogInstalledMean2752.md. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open ShrincsGolf Finset OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.U2752
open _root_.Alias29.Contest (machinePrograms footprint extend runFixed)
open Short2755.Primary.RootGame.Counter92 (represented)
open Short2755.Primary.RootGame.Alias29.External (chance chance_ok)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins TS execute coinBound withCoins sameEV)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ind)
open _root_.Alias29.U2754.Images (request layouts fieldCount)
open _root_.Uniform2752.Machine (installedDraw idealEqTrial layoutPay layoutPay_nonneg)
open _root_.Uniform2752.Machine.Retained (reward reward_nonneg trialStep trialStep_mean installed failed)
open Short2755.Windows (biasFactor)
open Short2755.Primary.RootGame.Alias29.External.InstallGame (wins after)
open ShrincsGolfCandidate.CodeW (umean)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (key)
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 35000
set_option exponentiation.threshold 10000

abbrev Tables (D : Finset Query) := ↥D → BitVec 256

variable (a : Adversary SignerLog.sub.sizes) (Q : ℕ) (D : Finset Query)
  (σ : SecretKey → BitVec 128) (sites : ∀ sk j, request (σ sk) j ∈ D)

def lawAt (sk : SecretKey) (f : Tables D → ℚ) : ℚ :=
  (∑ u ∈ layouts, layoutPay (σ sk) D (sites sk) f u) / (fieldCount : ℚ)

def keptAt (sk : SecretKey) : Tables D → ℚ :=
  reward (machinePrograms SignerLog.sub) a Q D (failed SignerLog.sub D) sk

private theorem key_mean (f : SecretKey → ℚ) (nn : ∀ k, 0 ≤ f k) :
    expectedValue ($ᵗ SecretKey : ProbComp SecretKey) (fun k => castQ (f k)) =
      castQ (umean SecretKey f) := by
  have hp : 0 < (Fintype.card SecretKey : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold castQ
  rw [expectedValue_def, tsum_fintype, umean, Rat.cast_div, Rat.cast_sum, Rat.cast_natCast,
    ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_sum_of_nonneg
      (fun k _ => Rat.cast_nonneg.mpr (nn k)), ENNReal.ofReal_natCast]
  simp only [probOutput_uniformSample, ← mul_sum, div_eq_mul_inv, mul_comm]

theorem installed_eq :
    installed SignerLog.sub a Q D σ sites =
      castQ (umean SecretKey (fun sk => lawAt D σ sites sk (keptAt a Q D sk))) := by
  let pg := machinePrograms SignerLog.sub
  let bad := failed SignerLog.sub D
  let next := fun sk => trialStep pg a (σ sk) D bad (sites sk) sk
  have nn := reward_nonneg pg a Q D bad
  have single (sk : SecretKey) :
      Pr[wins Q | installedDraw (next sk)] = castQ (lawAt D σ sites sk (keptAt a Q D sk)) := by
    have eq := idealEqTrial (σ sk) D (sites sk) (keptAt a Q D sk) (nn sk)
      (next sk) (wins Q) (trialStep_mean pg a Q (σ sk) D bad (sites sk) sk)
    rw [eq, castQ, lawAt, Rat.cast_div, Rat.cast_natCast]
  have pos (sk : SecretKey) : 0 ≤ lawAt D σ sites sk (keptAt a Q D sk) :=
    div_nonneg (sum_nonneg fun u _ =>
      layoutPay_nonneg (σ sk) D (sites sk) (keptAt a Q D sk) (nn sk) u) (Nat.cast_nonneg _)
  change expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
    (fun sk => Pr[wins Q | installedDraw (next sk)]) = _
  rw [funext single]
  exact key_mean _ pos

/-- The continuation, including the actual capped signer and lifetime check. -/
def counted (sk : SecretKey) : OracleComp World (Bool × ℕ) :=
  _root_.Alias29.Contest.count (after (machinePrograms SignerLog.sub) a sk) 0

def tapeSize := univ.sup (fun sk : SecretKey => coinBound (counted a sk))

def coinMean (F : Coins → ℚ) : ℚ :=
  let draw := Classical.choice (represented (TS (tapeSize a)))
  draw.law.ev (fun i => F (draw.out i))

def paidWin (sk : SecretKey) (y : Tables D) (c : Coins) : ℚ :=
  if failed SignerLog.sub D sk y then 0 else
    if wins Q (execute (extend D ∅ y) c (counted a sk) 0) then 1 else 0

theorem coin_exact (sk : SecretKey) (y : Tables D) :
    coinMean a (paidWin a Q D sk y) = keptAt a Q D sk y := by
  unfold keptAt reward
  by_cases bad : failed SignerLog.sub D sk y
  · rw [if_pos bad]
    have z : paidWin a Q D sk y = fun _ => 0 := by
      funext c
      unfold paidWin
      rw [if_pos bad]
    rw [z]
    exact Short2755.Primary.RootGame.const (Classical.choice (represented (TS (tapeSize a)))).law 0
  rw [if_neg bad]
  let h := extend D ∅ y
  let ok := fun c => wins Q (execute h c (counted a sk) 0)
  have ev : 𝒮[runFixed h (after (machinePrograms SignerLog.sub) a sk) 0] =
      𝒮[TS (tapeSize a) >>= fun c => pure (execute h c (counted a sk) 0)] := by
    refine withCoins h (tapeSize a) (counted a sk) 0 ?_
    rw [Nat.zero_add]
    exact le_sup (f := fun k => coinBound (counted a k)) (mem_univ sk)
  have f : paidWin a Q D sk y = fun c => if ok c then 1 else 0 := by
    funext c
    unfold paidWin
    rw [if_neg bad]
  rw [f]
  change chance (TS (tapeSize a)) ok =
    chance (runFixed h (after (machinePrograms SignerLog.sub) a sk) 0) (wins Q)
  apply Rat.cast_injective (α := ℝ)
  apply (ENNReal.ofReal_eq_ofReal_iff (Rat.cast_nonneg.mpr (chance_ok _ _).1)
    (Rat.cast_nonneg.mpr (chance_ok _ _).1)).mp
  rw [(chance_ok _ _).2.2, (chance_ok _ _).2.2]
  symm
  refine (sameEV ev (fun x => ind (wins Q x))).trans ?_
  simp only [expectedValue_bind, expectedValue_pure]
  rfl

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

/-- The table law is stated for all tests, before the adversary's win test.
The exchange reindexes whole copies and keeps the actual private coins. -/
structure Preparation (X : PairValues Ω) where
  source : Ω → Half → Half → Tables D
  target : Ω → Half → Half → Tables D
  coin : Ω → Coins
  mixture : ∀ i j, ∀ F : Tables D → Coins → ℚ,
    univ.expect (fun ω => F (source ω i j) (coin ω)) =
      lawAt D σ sites (key i j) (fun y => coinMean a (F y))
  exchange : ∀ i j, ∃ π : Equiv.Perm Ω, ∀ ω,
    source (π ω) i j = target ω i j ∧ coin (π ω) = coin ω
  path : ∀ ω i j, paidWin a Q D (key i j) (target ω i j) (coin ω) ≤ X ω i j

variable {a Q D σ sites} {X : PairValues Ω}

theorem Preparation.installed_le (P : Preparation a Q D σ sites X) :
    installed SignerLog.sub a Q D σ sites ≤ castQ (gridMean X) := by
  rw [installed_eq]
  unfold castQ
  apply ENNReal.ofReal_le_ofReal
  apply Rat.cast_le.mpr
  apply pair_average
  intro i j
  exact column (lawAt D σ sites (key i j)) (keptAt a Q D (key i j))
    (fun ω => P.source ω i j) (fun ω => P.target ω i j) P.coin (coinMean a) (paidWin a Q D (key i j))
    (fun ω => X ω i j) (P.mixture i j) (coin_exact a Q D (key i j)) (P.exchange i j)
    (fun ω => P.path ω i j)

theorem Preparation.transfer (P : Preparation a Q D σ sites X)
    (domain : logDomain a ⊆ D) (complete : SignerLog.sub.Completeness)
    (covers : ∀ sk, footprint (liftM (SignerLog.sub.everyMessageSucceeds sk) :
      OracleComp World Bool) ⊆ D) :
    logWin a Q ≤ FAILURE + castQ biasFactor * castQ (gridMean X) :=
  (retained_transfer a Q D domain σ sites complete covers).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left P.installed_le bot_le))

#print axioms coin_exact
#print axioms installed_eq
#print axioms Preparation.installed_le
#print axioms Preparation.transfer
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
