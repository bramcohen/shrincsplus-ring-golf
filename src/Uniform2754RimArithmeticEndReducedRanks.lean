import Uniform2754RimArithmeticScaleGuard
import Uniform2754RimArithmeticScalePool

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce
open GuardPack Pool
set_option maxHeartbeats 2000000

abbrev Data := Hist (ℕ × ℕ)

def flat (cut : Cut) : Data :=
  Pool.bind (GuardPack.table.map fun z => (z, (z.1.1:ℤ))) fun z =>
  Pool.bind (turns.map fun A => (A,1)) fun A =>
  Pool.bind (turns.map fun B => (B,1)) fun B =>
    (List.range 16).map fun mask =>
    ((digit z.1.2 mask, five A B mask cut 255 (fun k => digit (getSide z k) mask)),
     (-1 : ℤ)^(((List.range 4).filter mask.testBit).length))

def sorted (cut : Cut) := compress (fun z => z.1*8192+z.2) (flat cut)

def moment (L : Data) (c h : ℕ) :=
  Pool.eval L (fun z => (z.1:ℤ)^c * (z.2:ℤ)^h)

theorem sorted_eq (cut : Cut) (c h : ℕ) :
    moment (sorted cut) c h = sieve cut c h := by
  rw [moment,sorted,eval_compress,flat,←fastSieve_eq]
  simp only [eval_bind]
  simp only [Pool.eval,List.map_map,Function.comp_def,one_mul,fastSieve,mul_assoc]

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce
