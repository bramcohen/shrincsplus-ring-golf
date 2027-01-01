import SignLogCapMomentFreshUpdate2752
import SignLogCapMomentFreshFull2752
import SignLogCapMomentFreshConcrete2752

/-! FreshCutClasses2752. -/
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

open Uniform2754.Calls (Width)
open Uniform2752.SignSheet15 (rate15)
variable (hD : ∀ (i : ℕ) (g : D → BitVec 256), scanQuery sub sk i ((m,g) : Sample D) ∈ D)

abbrev actual : Trace (D → BitVec 256) :=
  msgTrace sub sk (keyedView tree0 top) (keyedView mark0 top) m
    (sheetInner sheet15Flow
      (fun n h => feeAt sub sk (keyedView tree0 top) (keyedView mark0 top) n ((m,h) : Sample D))
      (fun n h => liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) n ((m,h) : Sample D)))

def WidthBound (i : ℕ) (j : Level) (g : D → BitVec 256) (w : Width) : Prop :=
  (𝔼 h : D → BitVec 256, if view sk top m tree0 mark0 i h = view sk top m tree0 mark0 i g then
    (if liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m,h) : Sample D) = some j ∧
        kindAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m,h) : Sample D) = .fresh ∧
        widthAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m,h) : Sample D) = w
      then quote sheet15Flow (actual sk top m tree0 mark0) (i+1) h else 0) else 0) ≤
  (blockRate BUDGET_SIGN ^ (b0C sk top m tree0 mark0 i (kap sk top m tree0 mark0 i g)) *
    (rate15 : ℝ) * (freshSlope j * zWidth w + freshOffset j)) *
    (𝔼 h : D → BitVec 256, if view sk top m tree0 mark0 i h = view sk top m tree0 mark0 i g ∧
      Uniform2752.PhysSelect.kind (markC sk top m tree0 mark0 i (kap sk top m tree0 mark0 i g))
        (fsC sk top m tree0 mark0 i (kap sk top m tree0 mark0 i g)) (h (q0C sk top m tree0 mark0 hD i (kap sk top m tree0 mark0 i g))) = .fresh w
      then (1 : ℝ) else 0)

theorem hfresh (i : ℕ) (j : Level)
    (run : Alias29.U2752.TreeQuery.Tree top)
    (entry : ∀ h, liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m,h) : Sample D) = some j →
      EntryGap sk top m tree0 mark0 h)
    (step : ∀ h, liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m,h) : Sample D) = some j →
      StepGap sk top m tree0 mark0 h)
    (seed : ∀ g, liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j →
      SeedSeen sk top m tree0 mark0 i g)
    (width : ∀ g, liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j →
      ∀ w, WidthBound sk top m tree0 mark0 hD i j g w) :
    let t := actual sk top m tree0 mark0
    part sheet15Flow t i j .fresh ≤
      sheet15Flow.gain 2 * t.inner i j 2 + weight t i j * sheet15Flow.loss 2 j := by
  refine hfresh_full (D := D)
    (fun n h => feeAt sub sk (keyedView tree0 top) (keyedView mark0 top) n ((m,h) : Sample D))
    (fun n h => liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) n ((m,h) : Sample D))
    (fun n h => kindAt sub sk (keyedView tree0 top) (keyedView mark0 top) n ((m,h) : Sample D))
    i j (view sk top m tree0 mark0 i) (fun h => widthAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m,h) : Sample D)) ?_
  rintro c ⟨g,rfl,hl⟩
  exact ⟨(q0C sk top m tree0 mark0 hD i (kap sk top m tree0 mark0 i g)),
    (b0C sk top m tree0 mark0 i (kap sk top m tree0 mark0 i g)), (markC sk top m tree0 mark0 i (kap sk top m tree0 mark0 i g)),
    (fsC sk top m tree0 mark0 i (kap sk top m tree0 mark0 i g)), update_iff sk top m tree0 mark0 hD hl (seed g hl) run entry step,
    same_class sk top m tree0 mark0 hl (seed g hl),width g hl⟩

#print axioms hfresh

end FreshCut
end
end Alias29.U2752.LogCap.Price
