import Uniform2754ChainOrderedProofNativePageLiteral
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Head
open Ending
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 20000000

def proposal (c k e : ℕ) (i : Bool) :=
  (List.range (min 29 (k+e+1))).foldr (fun a z =>
    let t : Fin 29 := ⟨a%29,Nat.mod_lt _ (by decide)⟩
    Ending.small c k i e 0 false t + ((Ending.small c k i e 0 true t) <<< 1024) + (z <<< 2048)) 0

def read (z : ℕ) (f : Bool) (s : Fin 29) :=
  (z >>> (1024*(s.val*2+f.toNat))) % (1 <<< 1024)

def row (c k e : ℕ) (i : Bool) (z : ℕ)
    (h : ∀ f s, read z f s = Ending.small c k i e 0 f s) : Row c :=
  ⟨k,i,e,0,read z,h⟩

macro "headRateRow " c:num k:num e:num i:term:arg : term =>
  `(row $c $k $e $i (pageLiteral (proposal $c $k $e $i)) (by decide +kernel))

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Head
