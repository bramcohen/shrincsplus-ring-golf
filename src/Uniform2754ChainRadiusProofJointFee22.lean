import Alias29ContactsPairRankLite
namespace RadiusMini.Fee
set_option maxHeartbeats 100000000
set_option maxRecDepth 31000
set_option exponentiation.threshold 300000
def k6 (x : Bool) := if x then 0 else 6
def pick (i : Fin 4) := decide (i=0)
def code (v : Bool) (R : Nat) :=
  (Alias29.PairLite.calcSum 16 7 8 k6 v R (fun _ => false) pick).toNat
def unpeel (R z : Nat) : Nat → Nat
  | 0 => z % R
  | n+1 => unpeel R (z/R) n
def fee (v : Bool) :=
  let R := code v 1 + 1
  unpeel R (code v R) 8
def a := 75187001146672229008608031147086504243851490652149765768765440
def b := 5338917506952318531738535634985393218698453593017085591576576
theorem early : fee false = a := by decide +kernel
theorem late : fee true = b := by decide +kernel
#print axioms early
#print axioms late
end RadiusMini.Fee
