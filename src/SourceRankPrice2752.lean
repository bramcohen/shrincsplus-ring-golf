import SourceMaskSum2752
import SourceScanCertificate2752

/-! SourceLean2752.md, Select hot rows before the two cold sums. -/
namespace RetainPacked2752.LaneFold
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

def jointWeight (u q k E L l m s : Nat) :=
  let r := pop l
  if s+(q-(k+E+L))+r ≤ q ∧ r*2 ≤ E+L ∧ E+L < 26+r*2 then
    (if 0 < r then 1 else 4) * MaskSum.one u k E L l m s
  else 0

def jointMask (u q : Nat) (C : Cells) (d : Fin 4) (inc fst : Bool)
    (w : State) (E L s m : Nat) :=
  let l := dueWord inc d m
  if m.testBit d.val then
    if fst = false ∨ 0 < pop l then
      pay (jointWeight u q w.k E L l m s)
        (C d {w with k := w.k+E+L} s m (pop l))
    else 0
  else 0

theorem jointMask_eq : jointMask = lastMask := by
  funext u q C d inc fst w E L s m
  simp only [jointMask, lastMask, jointWeight, MaskSum.one_eq, maskWeight]

variable (q : Nat) (ledger : List (List Nat)) (T : Tables)

def jointPlane (d : Fin 4) (inc fst : Bool) (w : State) (E L i j : Nat) :=
  applyState (fun v => add (fun s =>
    add (jointMask 16 q (selected q ledger T i j) d inc fst v E L s) 16)
      (v.k+E+L+1)) (profile w)

theorem jointPlane_eq : jointPlane q ledger T = rowPlane q ledger T := by
  funext d inc fst w E L i j
  simp only [jointPlane, jointMask_eq, rowPlane, lastRow]

def jointCold (inc fst : Bool) (w : State) (E L : Nat) :=
  let v := activated w E L
  let a := fun d => jointPlane q ledger T d inc fst w E L
  coldSum q 0 v (fun i j => a 0 i j + a 1 i j) +
    coldSum q 2 v (fun i j => a 2 i j + a 3 i j)

theorem jointCold_eq : jointCold q ledger T = twoCold q ledger T := by
  funext inc fst w E L
  simp only [jointCold, jointPlane_eq, twoCold]

def combinedPrice (fst : Bool) : Price :=
  fun inc _ w =>
    if q ≤ 28 then entryScan q w (jointCold q ledger T inc fst w)
    else lastPrice 16 q (shortLanes q ledger T) fst inc true w

theorem combinedPrice_eq : combinedPrice q ledger T = scanPrice q ledger T := by
  funext fst inc seen w
  simp only [combinedPrice, jointCold_eq, scanPrice]

#print axioms jointMask_eq
#print axioms jointPlane_eq
#print axioms jointCold_eq
#print axioms combinedPrice_eq
end RetainPacked2752.LaneFold
