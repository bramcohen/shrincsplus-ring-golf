import Uniform2752ReaderIssueDecision
import Uniform2752DrawJudge

/-! ReaderIssueBuckets2752 §4. Specialize the reply comparison to
the installed layers, including the refusal test. -/
namespace Uniform2752.Reuse.Mask.LogRows
open Alias29.Images.FieldTree.Sr (hWotsX K_HIT_144)
open Uniform2752.CountScreen Uniform2752.JudgeAll Uniform2752.SignerTables
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000

theorem judge_step {l : ℕ} (hl : l < 4) (c : Fin (newCT l)) (n k : ℕ) (a : BitVec 256) :
    (unitPolicy l c).step n k () a =
      if (judgeAll l c.val).ok a then .issue
      else if (judgeAll l c.val).bad a then .retry () else .skip () :=
  decision c n k a _ _ (DrawJudge.accept_strict_eq_ok hl c.val a)
    (DrawJudge.bad_iff_offered_sdiff_selected hl c.val a)

theorem gate_rank {l : ℕ} (hl : l < 4) (a : BitVec 256)
    (gate : hWotsX a < K_HIT_144 * carryT l * nHtx l) :
    hWotsX a % nHtx l < (layer l).words.card :=
  mod_lt_card hl (pos_of_cutoff gate)

end Uniform2752.Reuse.Mask.LogRows
