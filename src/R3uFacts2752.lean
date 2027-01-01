import R3uTriples2752

/-! See R3uIssue2752.md. -/
noncomputable section
namespace Uniform2752.Reuse.Mask.LogRows
open Alias29.Shortage (Ans)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

open ShrincsGolf Alias29.U2754.Images
open Short2755.Primary.RootGame.FitsCert
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000
variable {D : Finset Query} (C : Calls D)

/-- Only the zero-to-run direction is needed for issue. -/
structure RecordedZeros (C : Calls D) : Prop where
  top : ∀ d t c v, (C.ht2 d).zero t c v →
    recordedZero (D := D) (0,0,0,d) .ht2 t c v
  suffix : ∀ s t c v, (C.ht1 s).zero t c v →
    recordedZero (D := D) (0,0,s) .ht1 t c v
  branch : ∀ b t c v, (C.ht0 b).zero t c v →
    recordedZero (D := D) (0,b) .ht0 t c v

variable (hb : Bank.book ⊆ D)

def recordedTop (runs : RecordedZeros C) (d : Fin 412) (x : D → Ans) :
    UpperFacts (Ut₀ hb C) d x 3 :=
  topFacts hb C d x fun t c _ =>
    taggedLive hb (0,0,0,d) .ht2 t c ((C.ht2 d).zero t c) (runs.top d t c)

def recordedSuffix (runs : RecordedZeros C) (s : Tail) (x : D → Ans) :
    UpperFacts (Us₀ hb C) s x 2 :=
  suffixFacts hb C s x fun t c _ =>
    taggedLive hb (0,0,s) .ht1 t c ((C.ht1 s).zero t c) (runs.suffix s t c)

def recordedBranch (runs : RecordedZeros C) (b : Branch) (x : D → Ans) :
    UpperFacts (Ub₀ hb C) b x 1 :=
  branchFacts hb C b x fun t c _ =>
    taggedLive hb (0,b) .ht0 t c ((C.ht0 b).zero t c) (runs.branch b t c)

#print axioms recordedTop
#print axioms recordedSuffix
#print axioms recordedBranch
end Uniform2752.Reuse.Mask.LogRows
end
