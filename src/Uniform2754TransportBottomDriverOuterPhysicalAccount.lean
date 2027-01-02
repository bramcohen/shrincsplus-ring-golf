import Uniform2754TransportBottomDriverOuterPhysicalDispatch
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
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
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open ShrincsGolf (Message)
open Projection
namespace Fresh

open ShrincsGolf
open _root_.Uniform2754.Compiler
open _root_.Uniform2754.Menu (Label)
attribute [local irreducible] msg frame tab
section
variable {sz : Sizes} {D : Type}

open _root_.Uniform2754.Compiler.Tape.Outer
open _root_.Uniform2754.Menu.Transport (Table original)
open _root_.Uniform2754.Menu.Transport.QueueSite (Coord Accepted)
open _root_.Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Uniform2754.Compiler.Tape (gate)
set_option backward.isDefEq.respectTransparency false

open Stopped.Reader
open _root_.Uniform2754.Compiler.Tape (fair meanOf)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (mean mean_nn Family)
open _root_.Uniform2754.Compiler.Tape (fair)
variable {E : Type} [Fintype E] (ξ : Law E) (dec : E → BitVec 256 → Option Answer) (x : E → Scene)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (Network feeMean)
variable (Q : ℕ) (v : E → Table → Network) (a : InputAt (E × FibTab) → Table → _root_.Uniform2754.Compiler.Tape (Q-2) → ℚ)
variable {f : Failures} (h : usable f) (t : E → Carry)
def directDebit (e : E) (r : Starts) (T : Table) (d : _root_.Uniform2754.Compiler.Tape (Q-2))
    (fib : FibTab) (H : DigTab) :=
  debit (config (x e).game) r (Q-2) h (t e) (direct (v e T) Q T d (sampled (v e T))) fib H
theorem ready_rows (law : ∀ e, (x e).dist = decodeLaw (dec e))
    (nn : ∀ y T d, 0 ≤ a y T d)
    (other : E → Starts → Table → _root_.Uniform2754.Compiler.Tape (Q-2) → FibTab → DigTab → ℚ)
    (b : ℚ) (pos : 0 ≤ b)
    (rest : ∀ e r T d, (expectedValue (SF (dec e)) fun fib => expectedValue (ST (dec e)) fun H =>
      ENNReal.ofReal (other e r T d fib H : ℝ)) ≤ ENNReal.ofReal (b:ℝ))
    (due : ∀ e r T d, ∀ fib ∈ support (SF (dec e)), ∀ H ∈ support (ST (dec e)),
      a ((e,fib),r,H) T d ≤ directDebit x Q v h t e r T d fib H + other e r T d fib H) :
    billed ξ dec x (fun i => feeMean Q (a i)) ≤ ((Q-2:ℕ):ℚ)*(1/2^272) + b := by
  apply cap_billed ξ dec x Q law a nn _ (by positivity)
  intro e r T d
  have paid := player_price (direct (v e T) Q T d (sampled (v e T))) (Q-2) (dec e) (config (x e).game) r h (t e) (public_sample (v e T) Q T d)
  rw [Rat.cast_add,ENNReal.ofReal_add (Rat.cast_nonneg.mpr (by positivity)) (Rat.cast_nonneg.mpr pos)]
  refine le_trans ?_ (add_le_add paid (rest e r T d))
  rw [←expectedValue_add]
  apply expectedValue_mono_of_support
  intro fib hf
  rw [←expectedValue_add]
  apply expectedValue_mono_of_support
  intro H hH
  have eq := Rat.cast_le (K:=ℝ) |>.mpr (due e r T d fib hf H hH)
  rw [Rat.cast_add] at eq
  exact (ENNReal.ofReal_le_ofReal eq).trans ENNReal.ofReal_add_le
end

section
section
variable {sz : Sizes} {D : Type}

open _root_.Uniform2754.Compiler.Tape.Outer
open _root_.Uniform2754.Menu.Transport (Table original)
open _root_.Uniform2754.Menu.Transport.QueueSite (Coord Accepted)
open _root_.Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Uniform2754.Compiler.Tape (gate)
set_option backward.isDefEq.respectTransparency false

open Stopped.Reader
open _root_.Uniform2754.Compiler.Tape (fair meanOf)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (mean mean_nn Family)
open _root_.Uniform2754.Compiler.Tape (fair)
variable {E : Type} [Fintype E] (ξ : Law E) (dec : E → BitVec 256 → Option Answer) (x : E → Scene)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (Dispatch Network Family feeMean)
open Physical
variable {Q : ℕ} (p : E → Basis) (f : Failures) (v : E → Dispatch Q)
def plan (e : E × FibTab) := plugged (v e.1) e.2
variable (a : ∀ e r H, (plan v e).Inputs ((p e.1).scene f).game r H)
def book : Family (E × FibTab) Q where
  x e := (plan v e).applyAt
  game e := ((p e.1).scene f).game
  ans e := ((p e.1).scene f).dist
  same e := ((p e.1).scene f).law
  quiet e := ((p e.1).scene f).quiet
  trial e r H := (plan v e).trial _ r H ((plan v e).recordOf _ r H (a e r H))
  trigger e U r H L perm d := Network.tagged ((plan v e).applyAt U) Q _ r H U d L perm

def outerLaw := fibLaw ξ (encoded (f:=f) p)
def budgetFees (i : InputAt (E × FibTab)) := (a i.1 i.2.1 i.2.2).fee
def winsAt (i : InputAt (E × FibTab)) := (plan v i.1).reward (a i.1 i.2.1 i.2.2).sk (a i.1 i.2.1 i.2.2).oracle
theorem expected_charge :
    (book p f v a).audit.amount (outerLaw ξ p f) =
      billed ξ (encoded (f:=f) p) (originalScenes (f:=f) p) (winsAt p f v a) := rfl
theorem expected_fee :
    (book p f v a).audit.fee (outerLaw ξ p f) =
      billed ξ (encoded (f:=f) p) (originalScenes (f:=f) p) (fun i => feeMean Q (budgetFees p f v a i)) := rfl
end

variable {sz : Sizes} {D : Type}

open _root_.Uniform2754.Compiler.Tape.Outer
open _root_.Uniform2754.Menu.Transport (Table original)
open _root_.Uniform2754.Menu.Transport.QueueSite (Coord Accepted)
open _root_.Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Uniform2754.Compiler.Tape (gate)
set_option backward.isDefEq.respectTransparency false

open Stopped.Reader
open _root_.Uniform2754.Compiler.Tape (fair meanOf)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (mean mean_nn Family)
open _root_.Uniform2754.Compiler.Tape (fair)
variable {E : Type} [Fintype E] (ξ : Law E) (dec : E → BitVec 256 → Option Answer) (x : E → Scene)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (Dispatch Network Family feeMean)
open Physical
variable {Q : ℕ} (p : E → Basis) (f : Failures) (v : E → Dispatch Q)
variable (a : ∀ e r H, (plan v e).Inputs ((p e.1).scene f).game r H)

variable (h : usable f)
include h in
theorem raw_fit (g : E → Starts → Table → Rows → ℚ) (nf : ∀ e r T u, 0 ≤ g e r T u)
    (cover : ∀ e r T, ∀ fib ∈ support (SF (encoded (f:=f) p e)), ∀ H ∈ support (ST (encoded (f:=f) p e)),
      g e r T (combined fib H) ≤ winsAt p f v a ((e,fib),r,H) T) :
    rawAverage ξ (originalScenes (f:=f) p) g ≤ ENNReal.ofReal ((book p f v a).audit.amount (outerLaw ξ p f):ℝ) := by
  rw [expected_charge]
  refine charge_raw ξ _ _ (supply_eq p h) g nf _ ?_ cover
  intro i U
  unfold winsAt Dispatch.reward _root_.Uniform2754.Compiler.Tape.flag
  split <;> decide
theorem side_fit
    (other : E → Starts → Table → _root_.Uniform2754.Compiler.Tape (Q-2) → FibTab → DigTab → ℚ)
    (b : ℚ) (pos : 0 ≤ b)
    (rest : ∀ e r T d, (expectedValue (SF (encoded (f:=f) p e)) fun fib => expectedValue (ST (encoded (f:=f) p e)) fun H =>
      ENNReal.ofReal (other e r T d fib H : ℝ)) ≤ ENNReal.ofReal (b:ℝ))
    (due : ∀ e r T d, ∀ fib ∈ support (SF (encoded (f:=f) p e)), ∀ H ∈ support (ST (encoded (f:=f) p e)),
      (a (e,fib) r H).fee T d ≤ directDebit (originalScenes (f:=f) p) Q (fun e => (v e).applyAt) h (fun e => (p e).t)
        e r T d fib H + other e r T d fib H) :
    (book p f v a).actual (outerLaw ξ p f) ≤ ((Q-2:ℕ):ℚ)*(1/2^272) + b := by
  refine ((book p f v a).no_increase (outerLaw ξ p f) (fun e r H => (a e r H).nn)).trans ?_
  rw [expected_fee]
  exact ready_rows ξ _ _ Q (fun e => (v e).applyAt) (budgetFees p f v a) h (fun e => (p e).t)
    (supply_eq p h) (fun i => (a i.1 i.2.1 i.2.2).nn) other b pos rest due
end

variable {sz : Sizes} {D : Type}

open _root_.Uniform2754.Compiler.Tape.Outer
open _root_.Uniform2754.Menu.Transport (Table original)
open _root_.Uniform2754.Menu.Transport.QueueSite (Coord Accepted)
open _root_.Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Uniform2754.Compiler.Tape (gate)
set_option backward.isDefEq.respectTransparency false

open Stopped.Reader
open _root_.Uniform2754.Compiler.Tape (fair meanOf)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (mean mean_nn Family)
open _root_.Uniform2754.Compiler.Tape (fair)
variable {E : Type} [Fintype E] (ξ : Law E) (dec : E → BitVec 256 → Option Answer) (x : E → Scene)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (Dispatch Network Family feeMean)
open Physical
variable {Q : ℕ} (p : E → Basis) (f : Failures) (v : E → Dispatch Q)
variable (a : ∀ e r H, (plan v e).Inputs ((p e.1).scene f).game r H)

def retryShare (Q : ℕ) (b : ℚ) := ((Q-2:ℕ):ℚ)*(1/2^272) + b
structure Environment (amount raw : ℝ≥0∞) (b : ℚ) (h : usable f) where
  g : E → Starts → Table → Rows → ℚ
  nf : ∀ e r T u, 0 ≤ g e r T u
  rawLaw : amount ≤ rawAverage ξ (originalScenes (f:=f) p) g + raw
  cover : ∀ e r T, ∀ fib ∈ support (SF (encoded (f:=f) p e)), ∀ H ∈ support (ST (encoded (f:=f) p e)),
      g e r T (combined fib H) ≤ winsAt p f v a ((e,fib),r,H) T
  other : E → Starts → Table → _root_.Uniform2754.Compiler.Tape (Q-2) → FibTab → DigTab → ℚ
  pos : 0 ≤ b
  rest : ∀ e r T d, (expectedValue (SF (encoded (f:=f) p e)) fun fib => expectedValue (ST (encoded (f:=f) p e)) fun H =>
      ENNReal.ofReal (other e r T d fib H : ℝ)) ≤ ENNReal.ofReal (b:ℝ)
  due : ∀ e r T d, ∀ fib ∈ support (SF (encoded (f:=f) p e)), ∀ H ∈ support (ST (encoded (f:=f) p e)),
      (a (e,fib) r H).fee T d ≤ directDebit (originalScenes (f:=f) p) Q (fun e => (v e).applyAt) h (fun e => (p e).t)
        e r T d fib H + other e r T d fib H
theorem account {amount raw : ℝ≥0∞} {b : ℚ} {h : usable f} (env : Environment ξ p f v a amount raw b h) :
    amount ≤ ENNReal.ofReal ((book p f v a).audit.amount (outerLaw ξ p f):ℝ) + raw ∧
    (book p f v a).actual (outerLaw ξ p f) ≤ retryShare Q b := by
  exact ⟨env.rawLaw.trans (add_le_add (raw_fit ξ p f v a h env.g env.nf env.cover) le_rfl),
    side_fit ξ p f v a h env.other b env.pos env.rest env.due⟩
end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
