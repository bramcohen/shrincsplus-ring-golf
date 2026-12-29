import Uniform2752ReaderAccountPath
import Uniform2752ReaderPlacedWalk
import Uniform2752ReaderLogExterior

/-! Apply the path comparison to the four-family log. The sign and
verification hypotheses refer to the very same installed table and
shared walk used for the charge. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open _root_.Uniform2752.Reader.Prep
open _root_.Uniform2752.Reuse.Mask
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752
open _root_.Alias29.Contest (machinePrograms)
open Strong2754.Physical (decoderP)


open ReaderService
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)
attribute [local irreducible] frame
open _root_.Alias29.U2754.DigestP (Carry)
open _root_.Alias29.U2754.Digest (Answer)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open ShrincsGolf (Query Hash SecretKey)


namespace LogExterior
open InputBill (low mid high)
variable {Ω V : Type} {q : ℕ} (Us : Ω → Prop)
    (p : {o // Us o} → FourLeaf V) (adv : ShrincsGolf.Adversary SignerLog.sub.sizes)
    (g : {o // Us o} → Game Answer) (u : {o // Us o} → ReaderAtom q)

open Channel Channel.Live
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB

variable (tab : {o // Us o} → Fin (2^128) → Fin (2^128) → Hash)

def destination (o : {o // Us o}) (a s : Fin (2^128)) :=
  (p o).prepared.installed adv (g o) (u o) (key a s) (tab o a s)

def service (o : {o // Us o}) :=
  (schema ((p o).prepared.layer (g o) (u o))).service (Panel.suffix (u o).2.2)

variable [Fintype Ω]

theorem path_bound
    (X : Ω → Fin (2^128) → Fin (2^128) → ℚ) (x1 : ∀ ω a s, X ω a s ≤ 1)
    (Keep I L η : Ω → Fin (2^128) → Fin (2^128) → Prop)
    (P : _root_.Alias29.U2754.DigestP.Point) (y : _root_.Alias29.U2754.Digest.Answer)

    (T Kc : Ω → Fin (2^128) → Fin (2^128) → ℚ) (ε : ℚ)
    (cq : ∀ o, (p o).data.ChainQueries) (clear : ∀ o, Gated.Clear (p o).data.gates)
    (rs : ∀ o, RecShape (p o).data.R) (us : ∀ o, UpShape (p o).data.U)
    (pl : ∀ o a s, (p o).PlacedAt (g o) (u o) (key a s) (tab o a s))
    (rates : Rates Us p adv g u readerGamma)
    (paid : ∀ o a s, (if h : Us o then
      ((p ⟨o,h⟩).pay adv (g ⟨o,h⟩) (u ⟨o,h⟩)).fee else 0) ≤ T o a s)
    (hX : ∀ (ω : {ω // Us ω}) a s, X ω.1 a s ≤ ind (Keep ω.1 a s))
    (split : ∀ (ω : {ω // Us ω}) a s,
      SignSplitKG (machinePrograms SignerLog.sub) (key a s) (destination Us p adv g u tab ω a s)
      (service Us p g u ω) ((p ω).prepared.tree adv q) Desk.labels
      (fun _ => 1) (Keep ω.1 a s) (hits Us p adv g u ω) (I ω.1 a s) False (q-4))
    (descent : ∀ (ω : {ω // Us ω}) a s,
      DescentK (machinePrograms SignerLog.sub) (key a s) (destination Us p adv g u tab ω a s)
      (service Us p g u ω) ((p ω).prepared.tree adv q) Desk.labels
      (fun _ => 1) (Keep ω.1 a s) (hits Us p adv g u ω)
      (IGen (key a s) (service Us p g u ω) ((p ω).prepared.tree adv q) Desk.labels (q-4)) False
      (I ω.1 a s ∨ L ω.1 a s) False (η ω.1 a s) P [] y (q-4))
    (hε : (Fintype.card {ω // ¬ Us ω} : ℚ) = ε * Fintype.card Ω)
    (hIb : ∀ ω, (∑ a, ∑ s, ind (I ω a s)) ≤ ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) / 2^1500 +
      119808 * Short2755.Windows.floorQ * ∑ a, ∑ s, Kc ω a s)
    (hKb : ∀ ω, 119808 * (∑ a, ∑ s, Kc ω a s) ≤
      (∑ _ : Fin (2^128), ∑ _ : Fin (2^128), (account Us p adv g u ω).star) +
      119808 * (∑ _ : Fin (2^128), ∑ _ : Fin (2^128), (account Us p adv g u ω).M) +
        3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * ind (¬ Us ω))
    (hLb : ∀ ω, (∑ a, ∑ s, ind (L ω a s)) ≤
      ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * (6 * ((q-4 : ℕ) : ℚ) * Short2755.Windows.floorQ^2)) :
    (∑ ω, ∑ a, ∑ s, X ω a s) ≤
      (Fintype.card {ω // ¬ Us ω} : ℚ) * (2^128 * 2^128) +
        (∑ ω, ∑ a, ∑ s, (T ω a s + ind (η ω a s))) +
        ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) * launchDelta ε +
        ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) * (6 * ((q-4 : ℕ) : ℚ) * Short2755.Windows.floorQ^2) := by
  have fe := fees Us p adv g u (Fin (2^128)) (Fin (2^128)) readerGamma rates
  refine account_path Us (q-4) (machinePrograms SignerLog.sub) X x1
    (destination Us p adv g u tab) (service Us p g u) (fun o => (p o).prepared.tree adv q)
    (fun _ => Desk.labels) Keep I L η (fun o _ _ => hits Us p adv g u o) P y
    (fun o _ _ => account Us p adv g u o) T Kc ε hX ?_ split descent ?_ ?_
    (fun o _ _ => nn Us p adv g u o) ?_ fe.1 fe.2.1 fe.2.2 hε hIb hKb hLb
  · intro o a s
    exact (p o).placed_coupled adv (g o) (u o) (key a s) (tab o a s)
      (clear o) (rs o) (us o) (pl o a s)
  · intro o a s
    exact cover Us p adv g u o (cq o) (clear o) (rs o) (us o)
  · intro o a s
    exact (seeds Us p adv g u o (clear o)).symm.le
  · intro o a s
    exact (budget Us p adv g u o).trans_le (paid o a s)

end LogExterior
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
