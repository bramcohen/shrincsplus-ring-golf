import RetainRankPrune2752
import RetainMaskWeight2752

namespace RetainPacked2752.RankDispatch
open Alias29 RetainRankAxes2752
set_option autoImplicit false

def code (u b k : Nat) (n : Bool → Nat) (v : Bool) (R : Nat) (m d : PairLite.Mask) :=
  if PairLite.freeAt u b 0 n v R m = 0 then 0
  else (shortRank u b k n v R m d).toNat

theorem code_eq (b : Nat) (ok : Law b) (u k : Nat) (n : Bool → Nat) (v : Bool)
    (R : Nat) (m d : PairLite.Mask) :
    code u b k n v R m d = directCode u b k n v R m d := by
  rw [code, shortRank_eq _ _ _ _ _ _ _ _ ok, directCode]

def digit (u k E L l m : Nat) (v : Bool) (s : Nat) :=
  let H := fun a : Bool => if a then L else E
  if E+L ≤ 5 then
    digitAt (fun R => code u 7 k H v R (bits l) (bits m)) s
  else
    digitAt (fun R => PairLite.freeAt u 7 k H v R (bits l)) s

theorem digit_eq (ok : Law 7) : digit = maskDigit := by
  funext u k E L l m v s
  simp only [digit, maskDigit, code_eq 7 ok]

end RetainPacked2752.RankDispatch
