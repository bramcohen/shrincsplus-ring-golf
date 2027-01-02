import SignLogCapMomentLiveCoordinate2752

/-! FreshLiveScan2752. -/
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

abbrev LiveWidth (i : ℕ) (j : Level) (g : D → BitVec 256) (q : D) (w : Width) :=
  StageData sub sk (keyedView tree0 top) (keyedView mark0 top) top m i j
    (view sk top m tree0 mark0 i g) q
    (markC sk top m tree0 mark0 i (kap sk top m tree0 mark0 i g)) (fsC sk top m tree0 mark0 i (kap sk top m tree0 mark0 i g)) w

theorem live_price_width (j : Level) (w : Width)
    (cov : Covered (D := D) sk m)
    (hl : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j)
    (seed : SeedSeen sk top m tree0 mark0 i g)
    (q : D) (hq : (q : Query) = scanQuery sub sk i ((m,g) : Sample D))
    (x : LiveWidth sk top m tree0 mark0 i j g q w) :
  (𝔼 h : D → BitVec 256, if view sk top m tree0 mark0 i h = view sk top m tree0 mark0 i g then
    (if liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m,h) : Sample D) = some j ∧
        kindAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m,h) : Sample D) = .fresh ∧
        widthAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m,h) : Sample D) = w
      then quote sheet15Flow (actual sk top m tree0 mark0) (i+1) h else 0) else 0) ≤
  (blockRate BUDGET_SIGN ^ (b0C sk top m tree0 mark0 i (kap sk top m tree0 mark0 i g)) *
    (rate15 : ℝ) * (freshSlope j * zWidth w + freshOffset j)) *
    (𝔼 h : D → BitVec 256, if view sk top m tree0 mark0 i h = view sk top m tree0 mark0 i g ∧
      Uniform2752.PhysSelect.kind (markC sk top m tree0 mark0 i (kap sk top m tree0 mark0 i g))
        (fsC sk top m tree0 mark0 i (kap sk top m tree0 mark0 i g)) (h q) = .fresh w
      then (1 : ℝ) else 0) := by
  refine hfresh_w_concrete sub sk (keyedView tree0 top) (keyedView mark0 top) top m
    (i := i) (j := j) (view sk top m tree0 mark0 i g) q
    (b0C sk top m tree0 mark0 i (kap sk top m tree0 mark0 i g)) (markC sk top m tree0 mark0 i (kap sk top m tree0 mark0 i g))
    (fsC sk top m tree0 mark0 i (kap sk top m tree0 mark0 i g)) w x.st x.succ3 x.succ2 x.succ1 x.succ0
    ?_ ?_ x.hstop x.hstage0 x.hstage1 x.hstage2 x.hstage3
  · intro n h hn r hr
    exact cov h r ((calls_execute_mono (hashOf ((m,h) : Sample D)) (sub.image .sign)
      (entryOf sub sk ((m,h) : Sample D)) hn).subset hr)
  · intro h e live fresh wide
    have k := (view_iff_kap hl seed (g' := h)).mp e
    refine ⟨(scanQuery_class k).trans hq.symm,
      (cut_hmark i j _ h k live).symm,(cut_hfs i j _ h k live).symm,?_⟩
    have scan := x.scan h e live fresh wide
    rw [cut_hb i j _ h k live] at scan
    exact scan

#print axioms live_price_width

end FreshCut
end
end Alias29.U2752.LogCap.Price
