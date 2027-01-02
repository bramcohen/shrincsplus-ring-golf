import Mathlib.Tactic.Eval
import Uniform2752FinalPProductCellCompact

namespace Uniform2754.ChainDetailed.Product

theorem scalarAllOfRange {p : ℕ → Bool} {n : ℕ}
    (h : CellCommon.checkRange 0 n p = true) : (List.range n).all p = true := by
  apply List.all_eq_true.mpr
  intro r hr
  exact CellCommon.checkRange_zero h (List.mem_range.mp hr)


theorem cr {p : ℕ → Bool} {a b : ℕ}
    (h : CellCommon.checkRange a b p = true := by decide +kernel) :
    CellCommon.checkRange a b p = true := h

theorem blkOf (p : ℕ → Bool) {n : ℕ} (cs : List ℕ)
    (hc : CellCommon.CutsOK p 0 cs)
    (hs : CellCommon.cutsSorted 0 cs = true := by decide)
    (hl : cs.getLastD 0 = n := by decide) : (List.range n).all p = true :=
  scalarAllOfRange (hl ▸ CellCommon.checkRange_of_cuts cs 0 hs hc)

theorem all11 {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10)
    (b : ℕ) (hb : b < 11) : P b :=
  match b, hb with
  | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3 | 4, _ => h4
  | 5, _ => h5 | 6, _ => h6 | 7, _ => h7 | 8, _ => h8 | 9, _ => h9 | 10, _ => h10
  | _ + 11, h => False.elim (by omega)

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
