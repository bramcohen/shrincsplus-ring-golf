import Uniform2754RimArithmeticDefRank
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxRecDepth 8000
set_option maxHeartbeats 12000000

def wins : ℕ → ℕ → Word → Word → Bool
  | 0,_,_,_ => true
  | n+1,i,t,v =>
    decide (t[i]?.getD 0 ≤ v[i]?.getD 0) && wins n (i+1) t v

def paidWord (n i : ℕ) (t : Word) : ℤ :=
  (words.map fun v => if wins n i t v.1 then (2:ℤ)^n * v.2 else 0).sum

theorem wins_total :
    (words.map fun z => (z.2 : ℤ) * paidWord 4 0 z.1).sum = 16 * 13095 := by
  decide +kernel

#print axioms wins_total
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
