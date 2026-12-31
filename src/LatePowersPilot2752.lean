import LateDirectTables
import LateDirectBankSums

namespace Uniform2754.LateProduct.Fast.Bank.LatePowersPilot2752
set_option maxRecDepth 65000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 2000000
set_option Elab.async false

open Alias29 PairLite Sums

theorem geomZero (x : Nat) : Sums.geom x 0 = 1 := by
  unfold Sums.geom
  split
  · rfl
  split
  · rfl
  rw [Nat.pow_one, Nat.div_self (by omega)]

theorem priceZero (u b d R T : Nat) (i o : Bool) :
    applyPrice u b d R T 0 i o = fastTariff u b d R i o := by
  funext x y z w
  simp only [applyPrice, geomZero, Int.natCast_one, Int.mul_one]
  split
  · exact Eq.symm (by assumption)
  · rfl

def stepPow (p j : Nat) :=
  let h := p^2
  let a := p^20
  let b := a*h
  let c := b*h
  if j=2 then c*h else if j=4 then c else if j=6 then b else p^(28-j)

theorem stepPowEq (p j : Nat) : stepPow p j = p^(28-j) := by
  unfold stepPow
  dsimp only
  split
  · subst j
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
  split
  · subst j
    rw [← Nat.pow_add, ← Nat.pow_add]
  split
  · subst j
    rw [← Nat.pow_add]
  · rfl

def cheaper (p j : Nat) :=
  let f := PairLite.fall 28 j
  if f=0 then 0 else f*stepPow p j

theorem restEq (p j : Nat) : cheaper p j = remaining 28 p j := by
  simp only [cheaper, stepPowEq, remaining]

def powerTariff (u b R : Nat) (i o : Bool) (x y z w : Nat) :=
  let z₀ := axis b o w * fee u b 0 (offer0 b false R x y z w) i
  let A := fun a => axis b a x * fee u b 1 (offer1 b false R x y z w) a
  let B := fun c => axis b c y * fee u b 2 (offer2 b false R x y z w) c
  let C := fun r => axis b r z * fee u b 3 (offer3 b false R x y z w) r
  let F := fun v j => (cheaper (sumOffers u b v R x y z w) j : Int)
  if z₀=0 then 0 else expand i z₀ A B C F

theorem powerEq (u b R : Nat) (i o : Bool) :
    fastTariff u b 28 R i o = powerTariff u b R i o := by
  funext x y z w
  simp only [fastTariff, powerTariff, restEq]

theorem rateEq (f k : Nat) (i o : Bool) :
    Sums.rate f k 28 i o =
      (fun s =>
        let R := budget (width f) (block f) 28 0 i + 1
        Sums.read 28 k s R (wrap (powerTariff (width f) (block f) R i o)
          (points (block f))).toNat) := by
  funext s
  simp only [Sums.rate, boundPair, fast, show (28:Nat)-28 = 0 from rfl,
    priceZero, powerEq]

theorem sum4_28_true :
    (Sums.test poolTable 4 28 true false &&
     Sums.test poolTable 4 28 true true) = true := by
  simp only [Sums.test, rateEq]
  decide +kernel

#print axioms geomZero
#print axioms priceZero
#print axioms stepPowEq
#print axioms restEq
#print axioms powerEq
#print axioms rateEq
#print axioms sum4_28_true

end Uniform2754.LateProduct.Fast.Bank.LatePowersPilot2752
