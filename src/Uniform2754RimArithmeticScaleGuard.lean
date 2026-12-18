import Uniform2754RimArithmeticScaleTable
import Uniform2754RimArithmeticScaleLinear
import Uniform2754RimArithmeticCenterProof
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open GuardPack
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

def fastSieve (cut : Cut) (c h : ℕ) : ℤ :=
  (GuardPack.table.map fun z => (z.1.1 : ℤ) * (turns.map fun A => (turns.map fun B =>
    ((List.range 16).map fun mask =>
      (-1 : ℤ)^(((List.range 4).filter mask.testBit).length) *
      (digit z.1.2 mask : ℤ)^c *
      (five A B mask cut 255 (fun k => digit (getSide z k) mask) : ℤ)^h).sum).sum).sum).sum

theorem fastSieve_eq (cut : Cut) (c h : ℕ) : fastSieve cut c h = sieve cut c h := by
  simp only [fastSieve,GuardPack.table,←sideTable,List.map_map,sieve]
  apply congrArg List.sum
  apply List.map_congr_left
  intro g _
  simp only [Function.comp_apply,getSide_eq (g.w,packed g) (side g)]
  apply congrArg (fun z : List ℤ => (g.w:ℤ) * z.sum)
  apply List.map_congr_left
  intro A ha
  apply congrArg List.sum
  apply List.map_congr_left
  intro B hb
  apply congrArg List.sum
  apply List.map_congr_left
  intro m hm
  rw [centerAvoid_eq _ _ ha hb,GuardPack.avoid_eq _ _ (List.mem_range.mp hm),
    other_eq g ha hb cut m (List.mem_range.mp hm)]

def fastGuardTable : Moments := fun cut c h =>
  if h = 0 ∧ c ≤ 78 then centerValues[c]?.getD 0
  else fastSieve cut c h * 1020^(78-c-h)

theorem fastGuardTable_eq : fastGuardTable = guards := by
  funext cut c h
  unfold fastGuardTable
  split
  · next he =>
    rw [he.1,guards_center,centerGuard_eq c he.2]
  · rw [fastSieve_eq,guards_eq_sieve]

#print axioms fastGuardTable_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
