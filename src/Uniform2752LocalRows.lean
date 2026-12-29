import Uniform2752PlayerGuards

/-! The local step for rows 2..45 (Uniform2754WorkerThreeLowerDescent.md §5.2), on the deep rule.

At a first read of a deep cell `c` reached by a verifying unary or pair, the two tests are:
* output: the operands differ from the genuine ones `gen Δ c.1` and the projected reply equals
  the reference output (`ProjEq`);
* input: the first missing required input `μ` has submitted operand `U μ`.  This is exactly the
  deep part of the input event (`DeepEvent`).

* `required_of_miss`: no missing input means every required input is available (`Required`).
* `local_step`: a genuine output (`ProjEq`) with neither test gives genuine operands and every
  required input available.
* `no_input_test`: off `DeepEvent i`, the input test fails at the read of step `i`.
* `kind_unary`, `kind_pair`, `avail_next`, `avail_kids`: on an in-domain site the required inputs
  are the next degree `next l h` below the cap, and the two child zeros `kid l hj b` at the cap of
  a row below 45.

Left to the application: that the verifier's call at the location is this first read
(synchronization), and the transport of `avail` into the helper closure `C*` (`AvailSpec`, then
`close_restrict` and the prefix inclusion).
-/

set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Alias29.U2752.Coupled (Adaptive destFull dest_fresh dest_same Cells exchange sum_transfer)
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



variable {sz : Sizes} {K : Type} (Δ : Deep sz K)

/-- The required inputs of a deep location are available. -/
def Required (es : History sz) (l : Loc) : Prop :=
  match kind Δ l with
  | .unary μ => Δ.avail es μ = true
  | .pair a b => Δ.avail es a = true ∧ Δ.avail es b = true
  | _ => True

theorem required_of_miss (es : History sz) (c : DCell) (m : miss Δ es c = none) :
    Required Δ es c.1 := by
  unfold miss at m
  unfold Required
  split at m
  · next μ hk =>
    rw [hk]
    simp only
    by_contra a
    rw [if_neg a] at m
    cases m
  · next a b hk =>
    rw [hk]
    simp only
    by_cases ha : Δ.avail es a = true
    · rw [if_neg (by simpa using ha)] at m
      by_cases hb : Δ.avail es b = true
      · exact ⟨ha, hb⟩
      · rw [if_pos (by simpa using hb)] at m; cases m
    · rw [if_pos (by simpa using ha)] at m; cases m
  · next hu hp =>
    split
    · next μ hk => exact absurd hk (hu μ)
    · next a b hk => exact absurd hk (hp a b)
    · trivial

theorem local_step (es : History sz) (c : DCell) (ProjEq : Prop) (go : ProjEq)
    (no : ¬ (c.2 ≠ gen Δ c.1 ∧ ProjEq)) (ni : ¬ ∃ μ, miss Δ es c = some (μ, Δ.U μ)) :
    c.2 = gen Δ c.1 ∧ Required Δ es c.1 := by
  have g : c.2 = gen Δ c.1 := by
    by_contra d
    exact no ⟨d, go⟩
  refine ⟨g, ?_⟩
  cases e : miss Δ es c with
  | none => exact required_of_miss Δ es c e
  | some r =>
    obtain ⟨μ, o⟩ := r
    have := miss_gen Δ g e
    subst this
    exact absurd ⟨μ, e⟩ ni

theorem no_input_test (x : K × Coord → Label) (t : Raw sz Bool) {n : ℕ} (d : Tp n) (i : ℕ)
    (nd : ¬ DeepEvent Δ x t d i) (q : Query) (k : BitVec 256 → Raw sz Bool) (es : History sz)
    (rel : K × Coord → Bool) (c : DCell)
    (hr : Run ((schema Δ).service d) t x i = ((Raw.ask q k, es), rel)) (hc : cached q es = none)
    (hq : deepAt Δ q = some c) : ¬ ∃ μ, miss Δ es c = some (μ, Δ.U μ) :=
  fun ⟨μ, e⟩ => nd ⟨q, k, es, rel, c, μ, hr, hc, hq, e⟩

theorem kind_unary (l : Loc) (so : Δ.siteOK l.2.1 l.2.2.1)
    (h : l.2.2.2.val < (Bottom.cap l.2.1).val) : kind Δ l = .unary (next l h) := by
  have ns : ¬ (l.2.1.val = 45 ∧ l.2.2.2.val = 35) := by
    rintro ⟨a, b⟩
    have : (Bottom.cap l.2.1).val = 35 := by
      unfold Bottom.cap; simp [a]
    omega
  unfold kind
  rw [if_neg (not_not.mpr so), if_neg ns, dif_pos h]
  rfl

theorem kind_pair (l : Loc) (so : Δ.siteOK l.2.1 l.2.2.1) (e : l.2.2.2 = Bottom.cap l.2.1)
    (hj : l.2.1.val < 45) : kind Δ l = .pair (kid l hj false) (kid l hj true) := by
  have ns : ¬ (l.2.1.val = 45 ∧ l.2.2.2.val = 35) := fun ⟨a, _⟩ => by omega
  have nh : ¬ l.2.2.2.val < (Bottom.cap l.2.1).val := by rw [e]; exact lt_irrefl _
  unfold kind
  rw [if_neg (not_not.mpr so), if_neg ns, dif_neg nh, dif_pos ⟨e, hj⟩]
  rfl

theorem avail_next (es : History sz) (l : Loc) (so : Δ.siteOK l.2.1 l.2.2.1)
    (h : l.2.2.2.val < (Bottom.cap l.2.1).val) (r : Required Δ es l) :
    Δ.avail es (next l h) = true := by
  unfold Required at r
  rw [kind_unary Δ l so h] at r
  exact r

theorem avail_kids (es : History sz) (l : Loc) (so : Δ.siteOK l.2.1 l.2.2.1)
    (e : l.2.2.2 = Bottom.cap l.2.1) (hj : l.2.1.val < 45) (r : Required Δ es l) (b : Bool) :
    Δ.avail es (kid l hj b) = true := by
  unfold Required at r
  rw [kind_pair Δ l so e hj] at r
  cases b
  · exact r.1
  · exact r.2

#print axioms local_step
#print axioms avail_next
#print axioms avail_kids
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
