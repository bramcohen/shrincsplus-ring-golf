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

def cacheData0 : Nat := eval% IncompletePacked2752.pairs 61 true 0x494decc44574d3c21115d53e9c4f070243e6db4c03c11cd28a5114f070af47841115c931ffcc3eaf259c01e0c31354e912782bc298ba00c4d34af4803c468c80f9224f058789d540189eda569007a75757aaa449ecec83dc48222b83a4d04ca088aec14dd46222b82d36eb7a20cafbd134403d38472d35334f606dadd841115d81f70f3d044570ad43931115d9df8dba1048faff72113c0c40844f0382553c1c3c2984d47127fac3113c05d5bcc0857859c8e21c4a660427228e4710f10130ce8e32723c557ed1889e263b3a6227d5c91089e227526699d4754f4778a2343113de1950cc44f0cad2113e2deac0e839b912012647644c6f0898a991791325864714288997e91fa13292a4652008c98b91091394bc4407f8807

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
