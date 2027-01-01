import Uniform2752LargeFirstReadSieveItem
import Uniform2752InteriorBandLevelCost

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf BinKey menuOf)
open Uniform2752InteriorBandSieveBinsRef (maxGap)
open Uniform2752InteriorBandSieveUpperRef (SCALE CUT Tail levels profilesFor bestAt bestZero mxOf)
open Small.FirstBooks Reentry.LargePort.FirstCover

namespace Column

theorem empty_len {q : ℕ} {xs : List Arc} (r : ℕ) (empty : (gaps xs.toFinset).card = 0) :
    (firstPlan q r).len xs = 0 := by
  have none := card_eq_zero.mp empty
  have w : Small.windowDemand (C q) xs.toFinset = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine Finset.sup_le fun h _ => ?_
    simp only [none,resid,empty_product,image_empty,card_empty,Nat.zero_sub,zero_add]
    rw [Nat.div_eq_of_lt (Nat.sub_lt (by positivity) (by decide))]
  have cost : requiredCells q xs = 0 := by simp [requiredCells,w,empty]
  have ok : (firstPlan q r).len xs = 0 ∨
      8*((firstPlan q r).len xs-1) < requiredCells q xs := take_legal _ _ _ _ _
  omega

/-- Relax the ordered small-site sum after fixing the large set and
the names of the small donors. This includes the endpoint premium. -/
def purchase (q : ℕ) (xs : List Arc) (r z : ℕ) : ℚ :=
  let k := (firstPlan q r).len xs
  let N := (gaps xs.toFinset).card
  let c := requiredCells q xs
  (Small.fallNat r (xs.length+k) / (2048:ℚ)^(xs.length+k) *
    Family.premium xs.toFinset / ↑(∏ j ∈ range k, (c-8*j))) *
    (k.descFactorial z * ((3*N : ℚ)^(k-z) * (3*1024)^z))

theorem purchase_eq {q : ℕ} {xs : List Arc} {r z : ℕ} (i : ℕ) (hz : z ≤ (firstPlan q r).len xs) :
    (Nat.choose (i+z) i : ℚ) * purchase q xs r z / 26^(i+z) =
      Family.premium xs.toFinset * gridCharge q xs r i z := by
  unfold purchase gridCharge
  dsimp only
  rw [level_eq _ _ _ _ _ _ _ _ hz (empty_len r)]
  ring

theorem purchase_zero {q : ℕ} {xs : List Arc} {r z : ℕ} (past : (firstPlan q r).len xs < z) :
    purchase q xs r z = 0 := by
  simp [purchase,Nat.descFactorial_eq_zero_iff_lt.mpr past]

#print axioms purchase_eq
end Column
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
