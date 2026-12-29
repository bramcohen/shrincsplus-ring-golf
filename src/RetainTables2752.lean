import RetainSparseMenu2752
import RetainFeeBase2752

namespace RetainPacked2752
set_option autoImplicit false

structure Tables where
  front : Fin 4 → Nat → Nat → Nat → Bool → Panel
  rear : Nat → Nat → Nat → Bool → Nat → Panel
  rank : Nat → Nat → Nat → Nat → Nat → Nat

def late (lim v : Nat) := if v=4 ∨ v=8 then min 11 lim else 0

def limitAt (q s p : Nat) :=
  let n := q-(q-s-p)
  if n ≤ 5 then n else min q (if n ≤ 5 then 5 else if n ≤ 10 then 10 else n)

def rearSum (T : Tables) (r lim s p y j : Nat) (big : Bool) (a e i : Nat) :=
  add (fun v => pay (T.rank s p y j v) (T.rear r (late lim v) v big a e i)) 16

def menuGroups (q : Nat) (T : Tables) : Groups :=
  fun d m r b s p y D j a i =>
    menu q D i a (T.front d m r b)
      (fun big => rearSum T r (limitAt q s p) s p y j big a)

def priceTables (q : Nat) (ledger : List (List Nat)) (T : Tables) :=
  feeCalc q (basePrice ledger) (menuGroups q T)

def scoreTables (s : Config) (ledger : List (List Nat)) (T : Tables) :=
  priced s (priceTables s.q ledger T)

end RetainPacked2752
