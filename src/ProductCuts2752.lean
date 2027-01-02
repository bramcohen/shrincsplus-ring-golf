import Mathlib.Tactic.Eval
import Uniform2752FinalPProductCellCompact

namespace Uniform2754.ChainDetailed.Product

theorem scalarAllOfRange {p : ℕ → Bool} {n : ℕ}
    (h : CellCommon.checkRange 0 n p = true) : (List.range n).all p = true := by
  apply List.all_eq_true.mpr
  intro r hr
  exact CellCommon.checkRange_zero h (List.mem_range.mp hr)

#print axioms scalarAllOfRange

def b88 (s : String) : ℕ :=
  s.toList.foldl (fun acc ch =>
    let v := ch.toNat
    let d := if v < 44 then v - 35 else if v < 59 then v - 37 else if v < 92 then v - 38 else v - 39
    acc * 88 + d) 0

def decTz88 (s : String) : ℕ :=
  if s == "" then 0
  else match s.splitOn " " with
    | [b, t] => b88 b <<< t.toNat!
    | _ => b88 s

def decValT (s : String) : List (List ℕ) :=
  (s.splitOn ";").map fun r => if r == "" then [] else (r.splitOn ",").map decTz88

end Uniform2754.ChainDetailed.Product
