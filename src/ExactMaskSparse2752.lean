import ExactMaskRunData2752
namespace Alias29.PairLite.Tape.P1.RunData
open _root_.Alias29.PairLite.Tape.P2Kernel.Tile

def needed (P : PickRow) (Z k x y : Nat) :=
  (List.range Z).any fun z => P k x y z

theorem needed_of_pick (P : PickRow) (Z k x y z : Nat)
    (hz : z < Z) (hp : P k x y z = true) :
    needed P Z k x y = true :=
  List.any_eq_true.mpr ⟨z, List.mem_range.mpr hz, hp⟩
#print axioms needed_of_pick

def sparseLocals (q D b : Nat) (P : PickRow) (B : Rates) (A : Array Nat) :=
  let Z := Compact.ZC b
  let cs := Compact.tab 10 fun r => Compact.tab 9 fun y => Compact.tab Z fun z =>
    if (List.range 9).any (fun x => decide (size x ≤ r) && P (r-size x) x y z)
    then Compact.coeff 16 b D (q-r) y z else #[]
  (Compact.tab 6 fun k =>
    let m := Compact.matrices 16 b D k
    let a := A.getD k 0
    (Compact.tab 9 fun y =>
      Compact.pack (208*3*Z) (Compact.tab 9 fun x =>
        if !(needed P Z k x y) then 0 else
        let r := k+size x
        let n := q-r
        let v := ((cs.getD r #[]).getD y #[])
        let t := Compact.tab 3 fun f => Compact.tab (n+1) fun d =>
          if d<D then Compact.debit b B m k x (clipped n d y) f d
          else #[field 416 a (3*d+f)]
        Compact.pack3 208 Z fun z f =>
          if P k x y z then
            Compact.sum ((den 16 b)^n) (v.getD z #[]) (t.getD f #[])
          else 0)).toList).toList.flatten

def sparseBuild (q D b : Nat) (P : PickRow) (prev : Rates) : Compact.Sheet :=
  let B := Compact.load (Compact.data q prev)
  let A := Compact.tab 6 fun k =>
    Compact.pack3 416 (q+1-k) fun d f =>
      if d < D then 0 else arrival 16 b B f k d
  (sparseLocals q D b P B A, A.toList, Compact.wide 16 b q B)

def sparse (q D : Nat) (ms : List Nat) : Nat → Rates → List Compact.Sheet
  | 0, _ => []
  | n+1, B =>
    let P := chooseMask (ms.getD (8-n) 0)
    let S := sparseBuild q D (n+2) P B
    S :: sparse q D ms n (directOrWide P (Compact.output (n+2) S))

end Alias29.PairLite.Tape.P1.RunData
