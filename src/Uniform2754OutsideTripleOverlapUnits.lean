import Uniform2754OutsideTripleDepleteWholeTable

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Units
open Finset Contacts Batch ProbeRows
set_option autoImplicit false
set_option maxHeartbeats 120000000
set_option maxRecDepth 26000

private abbrev Row := ℕ × ℕ × ℕ × ℕ

private def readFee (rows : List Row) (b z p m : ℕ) : ℕ :=
  if z+3*m ≥ 62 then 2^48 else
    let row := rows.getD (z-b-1) (0,0,0,0)
    let i := (row.1 >>> (3*p)) % 8
    (row.2.2.2 >>> (49*(21*i+m))) % 2^49

private def buildRow (b : ℕ) (rows : List Row) : List Row :=
  let r := relevant b
  let allKeys := (List.range (b+1)).map (kids r)
  let keys := allKeys.eraseDups
  let reps := keys.map (fun k => allKeys.idxOf k)
  let cost := fun (p m : ℕ) =>
    if b+3*m ≥ 62 then 2^48 else
      let visits := ((kids r p).map fun e => readFee rows b e.2 (b+1) m).sum
      [1,2,4,6,12].foldl (fun v t =>
        if t ≤ m then max v (readFee rows b (b+3*t) p (m-t)) else v)
        (min (2^48) ((26*visits+2046)/2047))
  let fees := reps.flatMap fun p => (List.range 21).map (cost p)
  (pack 3 (allKeys.map fun k => keys.idxOf k), pack 6 reps, reps.length, pack 49 fees) :: rows

private def proposals := (List.range 62).foldr buildRow []

private def nextBill (w : ℕ) :=
  let f := fun m : ℕ => if m < 21 then (w >>> (49*m)) % 2^49 else 2^48
  pack 49 ((List.range 21).map fun m =>
    (1795*f (m+1)+192*f (m+2)+32*f (m+4)+16*f (m+6)+12*f (m+12)+2046)/2047)

private def bills : List ℕ :=
  let w := (proposals.getD 0 (0,0,0,0)).2.2.2
  ((List.range 8).foldl (fun (xs : List ℕ) _ => nextBill (xs.headD 0) :: xs) [w]).reverse

noncomputable section
private def rowAt (b : ℕ) : Row := (eval% proposals).getD b (0,0,0,0)
def indexRow (b : ℕ) := (rowAt b).1
def reprRow (b : ℕ) := (rowAt b).2.1
def nReps (b : ℕ) := (rowAt b).2.2.1
def costRow (b : ℕ) := (rowAt b).2.2.2
def billRow (h : ℕ) := (eval% bills).getD h 0

def cents : ℕ → ℕ
  | 0 => 181
  | 1 => 416
  | 2 => 904
  | 3 => 1923
  | 4 => 3924
  | 5 => 7425
  | 6 => 13506
  | 7 => 24481
  | 8 => 42173
  | _ => 0


def ix (b p : ℕ) := (indexRow b >>> (3*p)) % 8
def rep (b i : ℕ) := (reprRow b >>> (6*i)) % 64
def raw (b i m : ℕ) := (costRow b >>> (49*(21*i+m))) % 562949953421312
def fee (m b p : ℕ) := if b+3*m < 62 then raw b (ix b p) m else scale
def bill (h m : ℕ) := if m < 21 then (billRow h >>> (49*m)) % 562949953421312 else scale

def due (m b p : ℕ) (e : Token) :=
  if wholeEligible p e then fee m (wholeJump e) (b+1) else 0

def test (b i m : ℕ) := i ≥ nReps b ∨ 62 ≤ b+3*m ∨ raw b i m = scale ∨
    (26 * ((wholeRelevant b).map (due m b (rep b i))).sum ≤ 2047 * raw b i m ∧
    (1 ≤ m → fee (m-1) (b+3*1) (rep b i) ≤ raw b i m) ∧
    (2 ≤ m → fee (m-2) (b+3*2) (rep b i) ≤ raw b i m) ∧
    (4 ≤ m → fee (m-4) (b+3*4) (rep b i) ≤ raw b i m) ∧
    (6 ≤ m → fee (m-6) (b+3*6) (rep b i) ≤ raw b i m) ∧
    (12 ≤ m → fee (m-12) (b+3*12) (rep b i) ≤ raw b i m))
instance (b i m : ℕ) : Decidable (test b i m) := by unfold test; infer_instance

theorem lookup : ∀ b p : Fin 62, p.val ≤ b.val →
    ix b p < nReps b ∧ ix b p < 8 ∧ rep b (ix b p) ≤ p.val := by decide +kernel

theorem start : ∀ m : Fin 21, fee m 0 0 = bill 0 m := by decide +kernel
theorem endCost : ∀ h : Fin 9, 1000000 * bill h 0 ≤ scale * cents h := by decide +kernel
theorem mono : ∀ h : Fin 9, ∀ m : Fin 21, bill h m ≤ bill h (m.val+1) := by decide +kernel
theorem advance : ∀ h : Fin 8, ∀ m : Fin 21,
    1795 * bill h (m.val+1) + 192 * bill h (m.val+2) + 32 * bill h (m.val+4) +
    16 * bill h (m.val+6) + 12 * bill h (m.val+12) ≤ 2047 * bill (h.val+1) m :=
  by decide +kernel


#print axioms lookup
#print axioms start
#print axioms endCost
#print axioms mono
#print axioms advance
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Units
