import LateDirectTables
import LateDirectBankSums

namespace Uniform2754.LateProduct.Fast.Bank.LateAxesPilot2752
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

theorem stripGuard (i : Bool) (Z : Int) (A B C : Bool → Int) (F : Bool → Nat → Int) :
    (if Z=0 then 0 else expand i Z A B C F) = expand i Z A B C F := by
  split
  · subst Z
    simp only [expand, Int.zero_mul]
  · rfl

theorem flipAxis (u b R x y z w : Nat) (i : Bool) :
    fastTariff u b 28 R i true x y z w =
      if w ≤ FastRows.cap b then -fastTariff u b 28 R i false x y z w else 0 := by
  simp only [fastTariff, stripGuard]
  by_cases h : w ≤ FastRows.cap b <;>
    simp [expand, axis, signAxis, h, Int.neg_mul]

def both (b : Nat) (F : Grid) : List Quad → Int × Int
  | [] => (0,0)
  | (c,x,y,z,w)::xs =>
    let a := both b F xs
    let v := (c : Int) * F x y z w
    (a.1 + v, if w ≤ FastRows.cap b then a.2 - v else a.2)

theorem bothEq (u b R : Nat) (i : Bool) (xs : List Quad) :
    both b (fastTariff u b 28 R i false) xs =
    (wrap (fastTariff u b 28 R i false) xs, wrap (fastTariff u b 28 R i true) xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨c,x,y,z,w⟩ := a
    simp only [both, wrap, ih, flipAxis]
    split <;> simp only [Int.mul_neg, Int.sub_eq_add_neg, Int.mul_zero, Int.add_zero]

def selectSum (u b R : Nat) (i o : Bool) :=
  let pair := both b (fastTariff u b 28 R i false) (points b)
  if o then pair.2 else pair.1

theorem selectEq (u b R : Nat) (i o : Bool) :
    wrap (fastTariff u b 28 R i o) (points b) = selectSum u b R i o := by
  unfold selectSum
  rw [bothEq]
  cases o <;> rfl

theorem rateEq (f k : Nat) (i o : Bool) :
    Sums.rate f k 28 i o =
      (fun s =>
        let R := budget (width f) (block f) 28 0 i + 1
        Sums.read 28 k s R (selectSum (width f) (block f) R i o).toNat) := by
  funext s
  simp only [Sums.rate, boundPair, fast, show (28:Nat)-28 = 0 from rfl,
    priceZero, selectEq]

theorem sum4_28_false :
    (Sums.test poolTable 4 28 false false &&
     Sums.test poolTable 4 28 false true) = true := by
  simp only [Sums.test, rateEq]
  decide +kernel

#print axioms geomZero
#print axioms priceZero
#print axioms stripGuard
#print axioms flipAxis
#print axioms bothEq
#print axioms selectEq
#print axioms rateEq
#print axioms sum4_28_false

end Uniform2754.LateProduct.Fast.Bank.LateAxesPilot2752
