import IncompletePacked2752
import Uniform2754IncompleteD1RankCache
import Uniform2754IncompleteD1RankRunTotal

-- Regenerate with generators/IncompletePacked2752.py
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.LoadFamily
open _root_.Uniform2754.SideEval.Wide.RankColumn
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 80000000
set_option exponentiation.threshold 400000

def cacheData0 : Nat := eval% IncompletePacked2752.pairs 61 30 12 0x3ffc0000000eee0024a6fb7740090320dd100ce016744415573c7ccc0e3c6372eec0099ea0bb300700a82ccc05ab1c6aaa0d9bfc6aa8862328a6a2231270bfa66437832df99118efdf2a444c63ae60888ceec182dddc008f69a6660eb71b9d55437d7372551194388a9444ca8c0b4444cec6996cccc37acf6f222cee6c55c4473bf1b740ff000000003b800057fc0dd000159d0344002179f0cc002673402ec0005cfa0b300045ec82a80096f380a200478188264009921d09100482a78220045ae2b077000158f8198009e50d05500263d101440122c8e044011755e40cc009845f0220116dc04044045bd5800f00000000038000039c00d00000e300300001caa00b00000f300280001c76009000072cc020000661500700000e400180001d0f0050000724801000066dd003000072740080006629001000198b800000000ff

theorem cacheValid0 :
    verify (evalKey 0) 6 61 cacheData0 = true := by
  all_goals refine verifyJoin (by decide) ?_ ?_
  all_goals refine verifyJoin (by decide) ?_ ?_
  all_goals refine verifyJoin (by decide) ?_ ?_
  all_goals decide +kernel

#print axioms cacheValid0

def cacheValue0 (key : Nat) := query (evalKey 0) key 6 61 cacheData0

theorem cacheValueEq0 (key : Nat) : cacheValue0 key = evalKey 0 key :=
  queryEq cacheValid0 key

#print axioms cacheValueEq0
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.LoadFamily
