import Uniform2752PlayerPathReal
import Uniform2754FinalPEvent

/-! The comparison cases R, U and B of `pay_real`, reduced to named inputs taken from the paper
notes.  See §4.2 of `Uniform2754WorkerThreePlayerPath.md`.

* `Coupled` (Uniform2754WorkerThreeDeepRead.md §§3.2–3.3): at a common first read of a
  non-genuine address, the coupled destination word equals the service's answer unless an
  input event fires.  `rask_input` proves `RAsk ⊆ ∃ i < n, InputEvent i`.
* `SignSplit` (Uniform2754WorkerThreeDeepRead.md §5.2, Uniform2754WorkerThreeIssueLog.md
  §§4–5, Uniform2754WorkerThreeSignerVisit.md §§3–5): a first differing sign is a first
  inactive issuing place (priced in Uniform2754WorkerThreeLaunchPrice.md §3.1) or a sign
  whose higher data are unavailable.
* `Descent` (Uniform2754WorkerThreeDeepRead.md §6, Uniform2754WorkerThreeLowerDescent.md §5.3):
  a win on the service run is at an inactive verification place, fails the upper
  identification, fires an input or output test, or gives `Scan2754P.event P xs y`.
  `svc_of_descent` derives the `svc` premise of `pay_real` from it.
* `pay_cases`: `pay_real` with `RAsk` folded into U, so `R` is the first inactive issue,
  unavailable higher data, an inactive verification place, or a failed upper identification.
  `U` is the indicator of an input event on either walk.  `B` is an output hit or the digest
  event.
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


variable {sz : Sizes} {K : Type} (pg : Programs sz) (sk : SecretKey) (h : Hash)
  (p : Service sz (K × Coord)) (t : Raw sz Bool) (x : K × Coord → Label)

/-! ### RAsk -/

/-- **Named input** (Uniform2754WorkerThreeDeepRead.md §§3.2–3.3, with the Replay law §6
exchange): the coupled destination answers a common first read at a non-genuine address with
the service's word unless `InputEvent i` fires there.  That event is a prescribed packet
skipped for a missing input (§4.1 there), or a Bₚ case of Uniform2754WorkerThreePhysicalMenu.md
§4.3.  Constructing the coupled `h` with the installed law is not done here. -/
def Coupled (InputEvent : ℕ → Prop) (n : ℕ) : Prop :=
  ∀ i < n, real pg sk h p t i = Run p t x i →
    ∀ (q : Query) (k : BitVec 256 → Raw sz Bool) (es : History sz) (rel : K × Coord → Bool),
      Run p t x i = ((Raw.ask q k, es), rel) → cached q es = none → ¬ Gen sk q →
      ¬ InputEvent i →
      h q = p.answer es q (PublicRun.visible x ((p.machine t).merge (Run p t x i)))

theorem rask_input (InputEvent : ℕ → Prop) (n : ℕ) (c : Coupled pg sk h p t x InputEvent n)
    (r : RAsk pg sk h p t x n) : ∃ i < n, InputEvent i := by
  obtain ⟨i, hi, ei, di, q, k, es, rel, hz, g⟩ := r
  refine ⟨i, hi, ?_⟩
  by_contra ne
  have ei' := ei
  have di' := di
  rw [hz] at ei' di'
  have cn := diff_ask pg sk h p t x ei' di'
  have a := c i hi ei q k es rel hz cn g ne
  apply di
  rw [hz]
  rw [hz] at a
  change ((k (h q), .read q (h q) :: es), _) =
    ((k ((cached q es).getD _), .read q ((cached q es).getD _) :: es), _)
  rw [cn, Option.getD_none, ← a]
  rfl

/-! ### RSign -/

/-- **Named input** (Uniform2754WorkerThreeDeepRead.md §5.2, Uniform2754WorkerThreeIssueLog.md
§§4–5, Uniform2754WorkerThreeSignerVisit.md §§3–5).  On a common prefix a successful sign at an
active place gives the physical string byte for byte.  So a first differing sign is the first
inactive issuing place (priced in Uniform2754WorkerThreeLaunchPrice.md §3.1, unrefereed), or
a sign whose higher data are not available under the chosen higher rule. -/
def SignSplit (FirstInactiveIssue HigherUnavailable : Prop) (n : ℕ) : Prop :=
  RSign pg sk h p t x n → FirstInactiveIssue ∨ HigherUnavailable

/-! ### svc -/

/-- **Named input** (Uniform2754WorkerThreeDeepRead.md §6, Uniform2754WorkerThreeLowerDescent.md
§5.3, and the upper part of Uniform2754WorkerThreeIssueLog.md §6.1).  Take a winning
verification on the serviced history at an active place, with the upper identification
(upper operands, cuts, nonce, argument mark, the four clear address tests), and with no input
or output test.  It gives the digest event at the submitted digest `y`, with point `P` and
issued list `xs`. -/
def Descent (w : RunState sz (K × Coord) → ℚ) (InactiveVerify UpperFail InputEv OutputHit : Prop)
    (P : _root_.Alias29.U2754.DigestP.Point) (xs : List _root_.Alias29.U2754.Digest.Answer)
    (y : _root_.Alias29.U2754.Digest.Answer) (n : ℕ) : Prop :=
  0 < w (Run p t x n) → InactiveVerify ∨ UpperFail ∨ InputEv ∨ OutputHit ∨
    Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event P xs y

theorem svc_of_descent (w : RunState sz (K × Coord) → ℚ) (w1 : ∀ z, w z ≤ 1)
    (InactiveVerify UpperFail InputEv OutputHit : Prop) (P : _root_.Alias29.U2754.DigestP.Point)
    (xs : List _root_.Alias29.U2754.Digest.Answer) (y : _root_.Alias29.U2754.Digest.Answer)
    (n : ℕ) (d : Descent p t x w InactiveVerify UpperFail InputEv OutputHit P xs y n)
    (U : ℚ) (hU : ind InputEv ≤ U) (U0 : 0 ≤ U) :
    w (Run p t x n) ≤ ind (InactiveVerify ∨ UpperFail) + U +
      ind (OutputHit ∨ Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event P xs y) := by
  have a := ind_nn (InactiveVerify ∨ UpperFail)
  have b := ind_nn (OutputHit ∨ Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event P xs y)
  have wl := w1 (Run p t x n)
  by_cases pos : 0 < w (Run p t x n)
  · rcases d pos with r | r | r | r | r
    · rw [ind_one (Or.inl r)]; linarith
    · rw [ind_one (Or.inr r)]; linarith
    · rw [ind_one r] at hU; linarith
    · rw [ind_one (Or.inl r)]; linarith
    · rw [ind_one (Or.inr r)]; linarith
  · linarith

/-! ### Assembly -/

/-- `pay_real` with the three reductions.  `R` is the first inactive issue, unavailable higher
data, an inactive verification place, or a failed upper identification.  `U` is the indicator
of an input event, on the serviced run or at a common first read.  `B` is an output hit or the
digest event. -/
theorem pay_cases {Ω : Type} [Fintype Ω] (n : ℕ) (pg : Ω → Programs sz)
    (hh : Ω → Fin (2^128) → Fin (2^128) → Hash) (pp : Ω → Service sz (K × Coord))
    (tt : Ω → Raw sz Bool) (xx : Ω → K × Coord → Label)
    (w : RunState sz (K × Coord) → ℚ) (w0 : ∀ z, 0 ≤ w z) (w1 : ∀ z, w z ≤ 1)
    (InputEvent : Ω → Fin (2^128) → Fin (2^128) → ℕ → Prop)
    (FirstInactiveIssue HigherUnavailable InactiveVerify UpperFail InputEv OutputHit :
      Ω → Fin (2^128) → Fin (2^128) → Prop)
    (P : Ω → Fin (2^128) → Fin (2^128) → _root_.Alias29.U2754.DigestP.Point)
    (xs : Ω → Fin (2^128) → Fin (2^128) → List _root_.Alias29.U2754.Digest.Answer)
    (y : Ω → Fin (2^128) → Fin (2^128) → _root_.Alias29.U2754.Digest.Answer)
    (coupled : ∀ ω a s, Coupled (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) (InputEvent ω a s) n)
    (split : ∀ ω a s, SignSplit (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω)
      (FirstInactiveIssue ω a s) (HigherUnavailable ω a s) n)
    (descent : ∀ ω a s, Descent (pp ω) (tt ω) (xx ω) w (InactiveVerify ω a s) (UpperFail ω a s)
      (InputEv ω a s) (OutputHit ω a s) (P ω a s) (xs ω a s) (y ω a s) n) :
    let W := fun ω a s => w (real (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) n)
    let R := fun ω a s => FirstInactiveIssue ω a s ∨ HigherUnavailable ω a s ∨
      InactiveVerify ω a s ∨ UpperFail ω a s
    let U := fun ω a s => ind (InputEv ω a s ∨ ∃ i < n, InputEvent ω a s i)
    let B := fun ω a s => OutputHit ω a s ∨
      Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event (P ω a s) (xs ω a s) (y ω a s)
    (∑ ω, ∑ a, ∑ s, W ω a s) ≤
      (∑ ω, ∑ a, ∑ s, ind (R ω a s)) + (∑ ω, ∑ a, ∑ s, U ω a s) +
        (∑ ω, ∑ a, ∑ s, ind (B ω a s)) +
        (2^128 : ℕ) * ∑ ω, (J (states (xx ω) (pp ω) (tt ω) n) : ℚ) := by
  intro W R U B
  apply pay (2^128) (fun ω => states (xx ω) (pp ω) (tt ω) n) W U R B
  intro ω a s
  have i := incl_real (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) n w w0 w1
  have hU : ind (InputEv ω a s) ≤ U ω a s := by
    show ind _ ≤ ind _
    unfold ind
    by_cases e : InputEv ω a s
    · rw [if_pos e, if_pos (Or.inl e)]
    · rw [if_neg e]
      split <;> norm_num
  have v := svc_of_descent (pp ω) (tt ω) (xx ω) w w1 _ _ _ _ _ _ _ n (descent ω a s)
    (U ω a s) hU (ind_nn _)
  have hI : ind (IGen (key a s) (pp ω) (tt ω) (xx ω) n) =
      ind (a.val ∈ la (states (xx ω) (pp ω) (tt ω) n) ∨ s.val ∈ lh (states (xx ω) (pp ω) (tt ω) n)) := by
    unfold ind IGen
    rw [key_lo, key_hi]
  rw [hI] at i
  have nR := ind_nn (R ω a s)
  have nU : 0 ≤ U ω a s := ind_nn _
  have nB := ind_nn (B ω a s)
  have nI := ind_nn (a.val ∈ la (states (xx ω) (pp ω) (tt ω) n) ∨
    s.val ∈ lh (states (xx ω) (pp ω) (tt ω) n))
  have wr := w1 (real (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) n)
  show w _ ≤ _
  by_cases ra : RAsk (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) n
  · have u1 : U ω a s = 1 :=
      ind_one (Or.inr (rask_input _ _ _ _ _ _ _ n (coupled ω a s) ra))
    linarith
  by_cases rs : RSign (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) n
  · have r1 : ind (R ω a s) = 1 := by
      apply ind_one
      rcases split ω a s rs with f | f
      · exact .inl f
      · exact .inr (.inl f)
    linarith
  have z : ind (RAsk (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) n ∨
      RSign (pg ω) (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) n) = 0 := by
    unfold ind
    rw [if_neg (fun h => h.elim ra rs)]
  have r0 : ind (InactiveVerify ω a s ∨ UpperFail ω a s) ≤ ind (R ω a s) := by
    unfold ind
    by_cases e : InactiveVerify ω a s ∨ UpperFail ω a s
    · rw [if_pos e, if_pos (.inr (.inr e))]
    · rw [if_neg e]
      split <;> norm_num
  rw [z] at i
  linarith

#print axioms rask_input
#print axioms svc_of_descent
#print axioms pay_cases
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
