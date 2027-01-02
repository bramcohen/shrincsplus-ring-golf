import R3uStep2752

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
attribute [local irreducible] layoutDeep
variable {D : Finset Query} (hb : Bank.book ⊆ D) (C : Calls D)

def topFacts (d : Fin 412) (x : D → Ans)
    (rows : ∀ t c, (top hb C).tag hb d x = some (d,t,c) →
      LiveRow 2 (spTop hb d) c ((C.ht2 d).zero t c)) :
    UpperFacts (Ut₀ hb C) d x 3 :=
  stepFacts hb (k := 2) (top hb C) d x (spTop hb d) rows

def suffixFacts (s : Tail) (x : D → Ans)
    (rows : ∀ t c, (suffix hb C).tag hb s x = some (s,t,c) →
      LiveRow 1 (spSuffix hb s) c ((C.ht1 s).zero t c)) :
    UpperFacts (Us₀ hb C) s x 2 :=
  stepFacts hb (k := 1) (suffix hb C) s x (spSuffix hb s) rows

def branchFacts (b : Branch) (x : D → Ans)
    (rows : ∀ t c, (branch hb C).tag hb b x = some (b,t,c) →
      LiveRow 0 (spBranch hb b) c ((C.ht0 b).zero t c)) :
    UpperFacts (Ub₀ hb C) b x 1 :=
  stepFacts hb (k := 0) (branch hb C) b x (spBranch hb b) rows

#print axioms topFacts
#print axioms suffixFacts
#print axioms branchFacts

end Uniform2752.Reuse.Mask.LogRows
end
