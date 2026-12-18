import Uniform2754ImagesRecord
import Alias29RingLoop
import Uniform2754ImagesBottom
import Uniform2754ImagesTarget
namespace Alias29.U2754.Images.Bank
open ShrincsGolf OracleComp OracleSpec
open Uniform2754.Calls (Width)
open Alias29.Images.Ring
open Alias29.Images.FieldTree (Node)
open Alias29.Shortage.Final (table)
open Alias29.U2754.Digest (Place)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6500
set_option exponentiation.threshold 600
attribute [local irreducible] book table initialData
structure Matches (p : Plan) (key : BitVec 128) (s : Place) : Prop where
  hdr : p.hdr = BitVec.ofNat 64 (231 + (owner s).val*256)
  seed : p.key = key
  height : p.h = profile s

variable {p : Plan} {key : BitVec 128} {s : Place} (m : Matches p key s)
include m
theorem stageInput (j : Fin 46) (d : ℕ → Node) (i : ℕ) :
    (p.stage j.val d).input i = (batch key s j d).input i := by
  unfold Batch.input
  by_cases a : j.val = 45
  · have g : (p.stage j.val d).guard ≠ 0#64 := by rw [a];exact Plan.guardNe
    rw [if_neg g]
    simp only [batch,a,if_true,Plan.stage,m.seed]
    rw [if_neg (by decide)]
  · have l : j.val < 45 := by omega
    rw [Plan.guardEq l,if_pos rfl]
    simp only [batch,a,if_false,Plan.stage,Plan.normLayer j.isLt]
    rw [if_pos (by decide)]

theorem stageData (c : Context) (j : Fin 46) (d : ℕ → Node) :
    (evalWithAnswerFn (table c) (p.stage j.val d).work).data = applyRow key s c j d := by
  have w : (p.stage j.val d).width = (batch key s j d).width := by
    simp only [Plan.stage,Plan.normLayer j.isLt,batch,m.height]
  unfold applyRow Batch.work
  rw [w]
  exact sweepData _ _ _ m.hdr (Plan.normLayer j.isLt) (stageInput m j d) _ _
#print axioms stageData
end
end Alias29.U2754.Images.Bank
