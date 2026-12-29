import Uniform2752PlayerGuards

/-! The finite-sum wiring of PlayerResidual2752.md §6.

* `Ask`, `Star`, `Mid`: slot predicates on the serviced walk.  `Star` is an ask at the reserved
  query `⟨0, 255⟩`, repeats included.  `Mid` is a fresh ask decoded by the middle record with a
  §4.2 hit.  `starCount` and `middleCount` count them over the `N` slots on usable samples.
* `launchDelta ε = 2⁻¹⁵⁰⁰ + 3115008 · 2⁴⁰ · floorQ · ε`.
* `residualR I L`: the disjunction `R` of `pay_cases_keep_g` at the chosen arguments
  (FirstInactiveIssue = I, HigherUnavailable = False, InactiveVerify = False, UpperFail = I ∨ L).
  `ind_residual`: `ind R ≤ ind I + ind L`.
* `residual_sum`: from the three intermediate inequalities of §6, as unnormalized sums over a
  finite sample space of size `W`,
  `∑ ind R ≤ floorQ · ∑ starCount + 119808 · floorQ · ∑ middleCount + W · launchDelta ε
     + W · 6 N floorQ²`.

Inputs left (paper, PlayerResidual §§3–5): the launch bound on `I`, the `K` bound by star and
middle counts, and the linked-exception bound on `L`.
-/

set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter (ActionRate actionTable2752 actionTable2752_valid)
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (frame frame_eq msg words)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal
open Channel.Live

open _root_.Alias29.Contest
open Alias29.U2752.PlayerPath (hits hitPairs pair_count)




variable {sz : Sizes} {K : Type}

open Uniform2754.Calls.Wire (Ring)

section slots
variable (p : Service sz (K × Coord)) (t : Raw sz Bool) (x : K × Coord → Label)

def Ask (i : ℕ) (q : Query) (es : History sz) : Prop :=
  ∃ k rel, Run p t x i = ((Raw.ask q k, es), rel)

/-- The reserved query at integer 255. -/
def starQuery : Query := ⟨0, BitVec.ofNat 512 255⟩

def Star (i : ℕ) : Prop := ∃ es, Ask p t x i starQuery es

def Mid {V : Type} (md : MData V) (hid : History sz → V → Prop) (i : ℕ) : Prop :=
  ∃ q es r, Ask p t x i q es ∧ cached q es = none ∧ md.decode q = some r ∧ md.Hit hid es r

def starCount (Usable : Prop) (N : ℕ) : ℚ :=
  ∑ i : Fin N, ind (Usable ∧ Star p t x i.val)

def middleCount {V : Type} (md : MData V) (hid : History sz → V → Prop) (Usable : Prop) (N : ℕ) :
    ℚ :=
  ∑ i : Fin N, ind (Usable ∧ Mid p t x md hid i.val)

end slots

def launchDelta (ε : ℚ) : ℚ := 1 / 2^1500 + 3115008 * 2^40 * Short2755.Windows.floorQ * ε

/-- `R` of `pay_cases_keep_g` at the arguments of PlayerResidual §2. -/
def residualR (I L : Prop) : Prop := I ∨ False ∨ False ∨ (I ∨ L)

theorem ind_residual (I L : Prop) : ind (residualR I L) ≤ ind I + ind L := by
  unfold residualR ind
  by_cases hi : I
  · rw [if_pos (Or.inl hi), if_pos hi]
    split <;> norm_num
  · by_cases hl : L
    · rw [if_pos (Or.inr (Or.inr (Or.inr (Or.inr hl)))), if_neg hi, if_pos hl]; norm_num
    · rw [if_neg (by tauto), if_neg hi, if_neg hl]; norm_num

theorem floorQ_nn : 0 ≤ Short2755.Windows.floorQ := by
  unfold Short2755.Windows.floorQ; positivity

set_option exponentiation.threshold 1600 in
theorem residual_sum {Z : Type} [Fintype Z] (I L : Z → Prop) (Kc star mid : Z → ℚ)
    (ε : ℚ) (N : ℕ)
    (hI : (∑ z, ind (I z)) ≤ (Fintype.card Z : ℚ) / 2^1500 +
      119808 * Short2755.Windows.floorQ * ∑ z, Kc z)
    (hK : 119808 * (∑ z, Kc z) ≤ (∑ z, star z) + 119808 * (∑ z, mid z) +
      3115008 * 2^40 * ε * (Fintype.card Z : ℚ))
    (hL : (∑ z, ind (L z)) ≤ (Fintype.card Z : ℚ) * (6 * N * Short2755.Windows.floorQ^2)) :
    (∑ z, ind (residualR (I z) (L z))) ≤
      Short2755.Windows.floorQ * (∑ z, star z) +
        119808 * Short2755.Windows.floorQ * (∑ z, mid z) +
        (Fintype.card Z : ℚ) * launchDelta ε +
        (Fintype.card Z : ℚ) * (6 * N * Short2755.Windows.floorQ^2) := by
  have pw : (∑ z, ind (residualR (I z) (L z))) ≤ (∑ z, ind (I z)) + ∑ z, ind (L z) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ => ind_residual (I z) (L z)
  have f0 := floorQ_nn
  have m := mul_le_mul_of_nonneg_left hK f0
  unfold launchDelta
  have e : Short2755.Windows.floorQ * (∑ z, star z) +
      119808 * Short2755.Windows.floorQ * (∑ z, mid z) +
      (Fintype.card Z : ℚ) * (1 / 2^1500 + 3115008 * 2^40 * Short2755.Windows.floorQ * ε) +
      (Fintype.card Z : ℚ) * (6 * N * Short2755.Windows.floorQ^2) =
      ((Fintype.card Z : ℚ) / 2^1500 + (Fintype.card Z : ℚ) * (6 * N * Short2755.Windows.floorQ^2)) +
      Short2755.Windows.floorQ * ((∑ z, star z) + 119808 * (∑ z, mid z) +
        3115008 * 2^40 * ε * (Fintype.card Z : ℚ)) := by ring
  have e2 : 119808 * Short2755.Windows.floorQ * (∑ z, Kc z) =
      Short2755.Windows.floorQ * (119808 * ∑ z, Kc z) := by ring
  rw [e]
  rw [e2] at hI
  linarith

#print axioms ind_residual
#print axioms residual_sum
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
