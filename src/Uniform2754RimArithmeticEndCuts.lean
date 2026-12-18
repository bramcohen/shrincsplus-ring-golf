import Uniform2754RimArithmeticEndBits

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Pool
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

private def costCutKey (v : List Bool × Cut) := 64 * maskKey v.1 + 8 * v.2.1 + v.2.2
private def selectedCuts : Hist (List Bool × Cut) :=
  firstByCut.map fun z => ((bits z.1.1,z.1.2),z.2)
private def lastCuts : Hist (List Bool × Cut) :=
  bind (signedBits 3) fun b => [((b++[true],(0,1)),1),((b++[true],(1,0)),1),
    ((b++[true],(0,0)),-2)]

private theorem cuts_checked : compress costCutKey selectedCuts = compress costCutKey lastCuts := by
  decide +kernel

theorem cut_reduction (f : List Bool → ℤ) (g : Cut → ℤ) :
    eval firstByCut (fun z => f (bits z.1) * g z.2) =
      selections 3 (fun b => f (b++[true])) * (g (0,1) + g (1,0) - 2*g (0,0)) := by
  have e := congrArg (fun L => eval L (fun z => f z.1 * g z.2)) cuts_checked
  simp only [eval_compress] at e
  have proj : eval selectedCuts (fun z => f z.1 * g z.2) =
      eval firstByCut (fun z => f (bits z.1) * g z.2) := by
    simp only [selectedCuts,eval,List.map_map,Function.comp_def]
  rw [← proj,e,lastCuts,eval_bind,← eval_signedBits,← eval_right]
  apply congrArg
  funext b
  simp only [eval_cons,eval_nil]
  ring

#print axioms cut_reduction
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
