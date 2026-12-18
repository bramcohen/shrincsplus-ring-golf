import Uniform2754ChainWarmProofTraceTable
import Lean.Elab.Term
import Lean.Meta.AppBuilder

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

elab "warmRate " u:num b:num q:num n:num t:num : term => do
  return Lean.mkNatLit (estimate u.getNat b.getNat q.getNat n.getNat t.getNat)

def fromList (xs : List Nat) : Row := fun i => xs.getD i 0

elab "warmRow " u:num b:num q:num n:num : term => do
  let xs := (List.range (n.getNat+1)).map fun i =>
    Lean.mkNatLit (estimate u.getNat b.getNat q.getNat n.getNat i)
  let values ← Lean.Meta.mkListLit (Lean.mkConst ``Nat) xs
  return Lean.mkApp (Lean.mkConst ``fromList) values
