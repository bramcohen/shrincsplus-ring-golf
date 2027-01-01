import SignLogCapMomentFreshStages2752

/-! FreshStagePrice2752. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Finset BigOperators
noncomputable section
set_option autoImplicit false
open Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
namespace FreshCut
variable {D : Finset Query} (sk : SecretKey) {α : Type} (top : OracleComp HashSpec α) (m : Message)
  (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
  (mark0 : Message → (D → Option (BitVec 256)) → Mark)


variable {i : ℕ} {g g' : D → BitVec 256}
variable (hD : ∀ (i : ℕ) (g : D → BitVec 256), scanQuery sub sk i ((m,g) : Sample D) ∈ D)

open Uniform2754.Calls (Width)

abbrev AtWidth (i : ℕ) (j : Level) (g : D → BitVec 256) (w : Width) :=
  StageData sub sk (keyedView tree0 top) (keyedView mark0 top) top m i j
    (view sk top m tree0 mark0 i g) (q0C sk top m tree0 mark0 hD i (kap sk top m tree0 mark0 i g))
    (markC sk top m tree0 mark0 i (kap sk top m tree0 mark0 i g)) (fsC sk top m tree0 mark0 i (kap sk top m tree0 mark0 i g)) w

def Covered : Prop :=
  ∀ h : D → BitVec 256, ∀ q ∈ readBefore sub sk m CYCLE_LIMIT h, q ∈ D

theorem price_width (j : Level) (w : Width)
    (cov : Covered (D := D) sk m)
    (hl : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j)
    (seed : SeedSeen sk top m tree0 mark0 i g)
    (x : AtWidth sk top m tree0 mark0 hD i j g w) :
    WidthBound sk top m tree0 mark0 hD i j g w := by
  refine hfresh_w_concrete sub sk (keyedView tree0 top) (keyedView mark0 top) top m
    (i := i) (j := j) (view sk top m tree0 mark0 i g) (q0C sk top m tree0 mark0 hD i (kap sk top m tree0 mark0 i g))
    (b0C sk top m tree0 mark0 i (kap sk top m tree0 mark0 i g)) (markC sk top m tree0 mark0 i (kap sk top m tree0 mark0 i g))
    (fsC sk top m tree0 mark0 i (kap sk top m tree0 mark0 i g)) w x.st x.succ3 x.succ2 x.succ1 x.succ0
    ?_ ?_ x.hstop x.hstage0 x.hstage1 x.hstage2 x.hstage3
  · intro n h hn r hr
    exact cov h r ((calls_execute_mono (hashOf ((m,h) : Sample D)) (sub.image .sign)
      (entryOf sub sk ((m,h) : Sample D)) hn).subset hr)
  · intro h e live fresh wide
    have k := (view_iff_kap hl seed (g' := h)).mp e
    refine ⟨(cut_hq (hD := hD) i j _ h k live).symm,
      (cut_hmark i j _ h k live).symm,(cut_hfs i j _ h k live).symm,?_⟩
    have scan := x.scan h e live fresh wide
    rw [cut_hb i j _ h k live] at scan
    exact scan

theorem hfresh_of_stages (i : ℕ) (j : Level)
    (run : Alias29.U2752.TreeQuery.Tree top)
    (cov : Covered (D := D) sk m)
    (entry : ∀ h, liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m,h) : Sample D) = some j →
      EntryGap sk top m tree0 mark0 h)
    (step : ∀ h, liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m,h) : Sample D) = some j →
      StepGap sk top m tree0 mark0 h)
    (seed : ∀ g, liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j →
      SeedSeen sk top m tree0 mark0 i g)
    (data : ∀ g, liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j →
      ∀ w, AtWidth sk top m tree0 mark0 hD i j g w) :
    let t := actual sk top m tree0 mark0
    part sheet15Flow t i j .fresh ≤
      sheet15Flow.gain 2 * t.inner i j 2 + weight t i j * sheet15Flow.loss 2 j :=
  hfresh sk top m tree0 mark0 hD i j run entry step seed
    (fun g hl w => price_width sk top m tree0 mark0 hD j w cov hl (seed g hl) (data g hl w))

#print axioms price_width
#print axioms hfresh_of_stages

end FreshCut
end
end Alias29.U2752.LogCap.Price
