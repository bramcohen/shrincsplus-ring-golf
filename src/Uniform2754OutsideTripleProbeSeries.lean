import Mathlib.Tactic.Eval

namespace OutsideProbeSeries
set_option autoImplicit false

private def row (d h b : Nat) : List (Int × Nat × Nat) :=
  (List.range h).flatMap fun i =>
    (List.range (2^i+1)).filterMap fun x =>
      let l : Int := (2*(x:Int)-1)*2^(9-i)
      let z := ((2*x+1)*2^(9-i)+d-1)/d
      if l < (d:Int)*b+37 ∧ b < z then
        some (l,z,if h=7 ∧ i=6 then 15 else 1)
      else none

private def ok (d p : Nat) (l : Int) : Bool :=
  decide (p=0 ∨ (d:Int)*((p-1:Nat):Int)+37 ≤ l)

private def mark (seen : List (Nat × Nat)) (b : Nat) :=
  let ps := seen.filter fun s => s.1 == b
  let es := (row 12 10 b).filter fun e =>
    decide (e.2.1 < 40) && ps.any (fun s => ok 12 s.2 e.1)
  seen ++ (es.map fun e => (e.2.1,b+1)).eraseDups

private def lookup (xs : List Nat) (b p : Nat) :=
  (xs.getD b 0 >>> (49*p)) % 2^49

def table (sparse future : Bool) (prev : List Nat) : List Nat :=
  let seen := if sparse then (List.range 40).foldl mark [(0,0)] else []
  let n := if future then 62 else 40
  let d := if future then 16 else 12
  let den := if future then 2047 else 2048
  (List.range n).foldr (fun b (rows : List Nat) =>
    let es := row d (if future then 7 else 10) b
    let pay := fun p : Nat =>
      if sparse && !seen.contains (b,p) then 2^48 else
      if b < p then (if future then 2^48 else 0) else
      let amount := (es.map fun e =>
        if ok d p e.1 then
          e.2.2 * (if e.2.1 ≥ n then 2^48 else lookup rows (e.2.1-b-1) (b+1))
        else 0).sum
      let base := ((if future then 28 else 30)*amount+den-1)/den
      let shift := if prev.isEmpty then 0 else if b+4 ≥ n then 2^48 else lookup prev (b+4) p
      min (2^48) (max base shift)
    let fields := (List.range (if sparse then 41 else n)).map pay
    fields.foldr (fun x a => x + (a <<< 49)) 0 :: rows) []

def layers : Nat → List Nat → List Nat
  | 0, _ => []
  | k+1, prev =>
    let xs := table false false prev
    xs ++ layers k xs

#print axioms table
#print axioms layers
end OutsideProbeSeries
