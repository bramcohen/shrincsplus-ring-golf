import Uniform2754ChainWarmProofTraceTable
import Mathlib.Tactic.Eval

/- Each literal is proposed during elaboration. Theorems about its value use
   ordinary kernel reduction of rowOK against the original books. -/
namespace WarmCore.Proposal

def encode (x d : Nat) :=
  let y := ((x <<< 500) + (d-1)) / d
  let s := y.log2 - 24
  let z := (y + ((1 <<< s) - 1)) >>> s
  if z = 2^25 then (s+1)*2^25 + 2^24 else s*2^25 + z

def stocks (a : Book) (k m t : Nat) : Array Nat :=
  ((List.finRange 16).map fun i => total (a i).rows (a i).freq k m t (a i).size).toArray

def fold (a : Array Nat) (i : Fin 16) (z : Int) :=
  ((List.finRange 16).map fun j => if orientation i j = z then a[j.val]! else 0).sum

def estimate (u b q n t : Nat) : Nat := Id.run do
  let k := q-n
  let m := n-t
  let (first,second) :=
    if b = 8 then (book16_8_1,book16_8_1)
    else if b = 7 then (book16_7_0,book16_7_2)
    else if u = 16 then (book16_1_0,book16_1_2)
    else if u = 32 then (book32_1_0,book32_1_2)
    else (book64_1_0,book64_1_2)
  let d := den (if b = 8 then 2025 else if b = 7 then 1445 else 255) q m t
  let x := stocks first k m t
  let y := if b = 8 then x else stocks second k m t
  let mut value := 0
  for i in List.finRange 16 do
    if b ≠ 1 || i.val = 0 then
      let p := fold x i 1
      let a := fold x i (-1)
      let r := fold y i 1
      let s := fold y i (-1)
      for j in [:q+1] do
        let slot := i.val*(q+1)+j
        let ix := if b = 8 then slot else 2*slot
        value := value + (encode (digit p j - digit a j) d <<< (35*ix))
        if b ≠ 8 && j ≠ q then
          value := value + (encode (digit (r+a) j - digit (s+p) j) (2*d) <<< (35*(ix+1)))
  return value

def fromList (xs : List Nat) : Row := fun i => xs.getD i 0

def estimateRow (u b q n : Nat) : List Nat :=
  (List.range (n + 1)).map (estimate u b q n)

def estimateFlat (u b q : Nat) : List Nat :=
  (List.range (q + 1)).map fun n => estimate u b q (q - n) 0

def estimateRows (u b q : Nat) : List (List Nat) :=
  (List.range (q + 1)).map fun n => estimateRow u b q (q - n)

end WarmCore.Proposal

namespace WarmCore

def rowSheet : List (List Nat) → Sheet
  | [] => fun _ _ => 0
  | row :: rows => put rows.length (Proposal.fromList row) (rowSheet rows)

def rowsOK (f : Shape) (q : Nat) : List (List Nat) → Bool
  | [] => true
  | row :: rows => rowOK f q rows.length (Proposal.fromList row) && rowsOK f q rows

theorem rowsLayer_aux (f : Shape) (q : Nat) :
    ∀ (rows : List (List Nat)), rowsOK f q rows = true →
      allBefore (fun n row => rowOK f q n row = true) rows.length (rowSheet rows)
  | [], _ => nilOK _ _
  | row :: rows, h => by
    simp only [rowsOK, Bool.and_eq_true] at h
    exact addOK h.1 (rowsLayer_aux f q rows h.2)

theorem rowsLayer (f : Shape) (q : Nat) (rows : List (List Nat))
    (hlen : rows.length = q + 1) (hok : rowsOK f q rows = true) :
    layerOK f q (rowSheet rows) := by
  unfold layerOK
  rw [← hlen]
  exact rowsLayer_aux f q rows hok

theorem rowsLayerOK (f : Shape) (q : Nat) (rows : List (List Nat))
    (hlen : rows.length = q + 1 := by rfl) (hok : rowsOK f q rows = true := by decide +kernel) :
    layerOK f q (rowSheet rows) := rowsLayer f q rows hlen hok
abbrev c7 : Shape := check book16_7_0 book16_7_2
abbrev c8 : Shape := last book16_8_1
abbrev c64 : Shape := init book64_1_0 book64_1_2

#print axioms rowsLayer
end WarmCore
