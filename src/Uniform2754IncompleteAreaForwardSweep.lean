import Uniform2754IncompleteSidePlanes
import Uniform2754IncompleteSideIndex
/-!
The forward tables of the area side bills, packed over blocks (the computable part, light to import:
no Mathlib).  See docs/reduction/AreaBlocks2752.md, §5.

A `Sweep` is one lane on one side: `S` blocks of starts, block `b` anchored at `Y0 + b·D` with the
area length `L`, the gap `g`.  Digit `b` of every packed vector belongs to block `b`.  The sweep runs
over the tile ends `e = 0 .. top`; row `e` holds, at entry `k`, the vector of the table values
`F_b e (lo+k)` for the previous positions `lo+k`, `lo = start e - g`, and its prefix sums `P`
(entry `k` of `P` is the sum of the entries `0 .. k`).

The value entering the tile `e` from the position `r` is read from row `r` at the cut `lo`
(`readRow`): the seed at `r = 0` plus the entries of row `r` below `lo`.  The fee of the row is applied
to all entries at once (`costRow`): the units of the area of block `b` at the endpoint `e` are
recomputed for the distances `(Y0 + b·D - e) mod 2049` (`dist`, `resid` .. `bankV`, the packed area
counts of `Uniform2754IncompleteAreaWidePack` for a vector of distances), and the price
`c₁·v + c₂·v·U`, with `c₁`, `c₂` the basic price `a₁/a₂` and `a₁/(a₂·Q)` rounded up, is rounded up
by `2^shift`.  `ok` collects the digit bounds the bridge needs; `out` lists the totals of the rows
`e` in the block of their digit, `b = (e - Y0)/D`.
-/
namespace Uniform2754.SideEval.Wide.Fwd
open Uniform2754.SideEval Uniform2754.SideEval.Wide

/-- `guard` of `Uniform2754IncompleteSideDigitVec`: every digit of `z` is below `2^k`, and `z` has
`n` digits. -/
def guardL (w n k z : Nat) := Nat.beq (Nat.land z (ones w n * (2^k-1))) z

/-- `upward` of `Uniform2754IncompleteSideCoefficient`. -/
def upw (a d : Nat) := (a+d-1)/d

/-- The computable area counts of `Uniform2754IncompleteAreaWidePack`, as there. -/
def areaSpan (j i : Nat) := 2^(11-j+i) % 2049
def areaQuot (j i : Nat) := 2^(11-j+i) / 2049
def below (o z s : Nat) :=
  let c := sub0 o (s*o) z
  c - sub0 o c o

structure Sweep where
  w : Nat
  S : Nat
  g : Nat
  top : Nat
  bits : Nat
  shift : Nat
  work : Nat
  len : Nat
  p : Nat
  Q : Nat
  L : Nat
  h : Nat
  m : Nat
  D : Nat
  Y0 : Nat
  I : Nat → Nat → Nat
  E : Nat → Nat → Nat

structure Row where
  pos : Nat
  lo : Nat
  tot : Nat
  P : Nat

structure St where
  rows : List Row
  ok : Bool
  out : List Nat

namespace Sweep
variable (s : Sweep)

def VW := s.S*s.w
def o := ones s.w s.S
def scale := 2^s.bits
def seedV := s.scale*s.o
def MV := 2^s.VW-1

/-- Entry `k` of a packed row. -/
def entry (k z : Nat) := (z >>> (k*s.VW)) &&& s.MV

/-- Row `row` read at `cut`: the seed at position 0 and the entries below `cut`. -/
def readRow (cut : Nat) (row : Row) : Nat :=
  cond (Nat.beq row.pos 0) s.seedV 0 +
    cond (Nat.ble cut row.lo) 0
      (cond (Nat.ble row.pos cut) row.tot (s.entry (cut-row.lo-1) row.P))

/-- The reads of the newest `n` rows at `lo`, packed at entry `pos - lo`. -/
def gather (lo : Nat) : Nat → List Row → Nat → Nat
  | 0, _, X => X
  | _, [], X => X
  | n+1, row :: rest, X => gather lo n rest (X + (s.readRow lo row <<< ((row.pos-lo)*s.VW)))

end Sweep

/-- `Nat.log2` below `2^fuel`, by structural recursion (the kernel unfolds `Nat.log2` slowly). -/
def lg : Nat → Nat → Nat
  | 0, _ => 0
  | f+1, r => cond (Nat.ble r 1) 0 (lg f (r/2) + 1)

/-- `decode` of `Uniform2754IncompleteSideIndex`, with `lg`. -/
def decodeS (b : Nat) : Nat × Nat := (10-lg 12 (radius b), b / radius b / 2)

/-- `base` of `Uniform2754IncompleteSideNumbers`, with `lg`. -/
def baseS (j x p : Nat) : Nat × Nat :=
  let d := min x (1024-x)
  if j = 10 ∧ d < 512 then
    let den := max 24 (2^(1+lg 12 (2*d+1)))
    (p*den+1000,1000*den)
  else if j < 10 ∧ (x = 0 ∨ x = 2^j) then
    let half := 2^(10-j)
    (p*max half 24,1000*half)
  else (p,1000)

/-- `residue` of `Uniform2754IncompleteSideWide` for the vector of distances `dv`: digit `q` is
`phase (dv q) i`. -/
def residD (w n dv : Nat) : Nat → Nat
  | 0 => reduceW (ones w n) (3074*ones w n-dv)
  | i+1 => reduceW (ones w n) (reduceW (ones w n) (2*residD w n dv i + 1024*ones w n))

/-- The packed area counts of `Uniform2754IncompleteAreaWidePack` for the distances `dv`. -/
def startD (w n dv j i : Nat) := reduceW (ones w n) (residD w n dv i + ones w n*(2049-areaSpan j i))

def hitsD (w n L dv j i : Nat) :=
  let o := ones w n
  let sp := areaSpan j i
  let t := L*2^i+1
  let a := startD w n dv j i
  let v := sub0 o (t*o) a
  let u := sub0 o (a+sp*o) (2049*o)
  (v-sub0 o v (sp*o)) + (u-sub0 o u (t*o))

def massD (w n L dv j i : Nat) := (L*2^i+1)*areaQuot j i*ones w n + hitsD w n L dv j i

def endsD (w n L dv j i : Nat) :=
  let o := ones w n
  let sp := areaSpan j i
  let a := startD w n dv j i
  2*areaQuot j i*o + below o (reduceW o (2049*o-a)) sp +
    below o (reduceW o ((L*2^i+2049)*o-a)) sp

def bankD (w n L : Nat) (I E : Nat → Nat → Nat) (dv j : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => bankD w n L I E dv j i + (massD w n L dv j i - endsD w n L dv j i)*I j i +
      endsD w n L dv j i*E j i

namespace Sweep
variable (s : Sweep)

/-- The digits of a residue bank. -/
def NR := 2048/s.D + s.S + 1

/-- The distances `q·D + ρ mod 2049` of the residue bank `ρ`. -/
def distR (ρ : Nat) := reduceW (ones s.w s.NR) (ρ*ones s.w s.NR + s.D*distances s.w s.NR)

/-- The units at level `j` for the distances `q·D + ρ`. -/
def bankR (j ρ : Nat) := bankD s.w s.NR s.L s.I s.E (s.distR ρ) j s.h

/-- `bankR`, selected by a literal match so that the kernel computes each bank once. -/
def bankAt (j ρ : Nat) : Nat :=
  match j, ρ with
  | 0, 0 => s.bankR 0 0
  | 0, 1 => s.bankR 0 1
  | 0, 2 => s.bankR 0 2
  | 0, 3 => s.bankR 0 3
  | 0, 4 => s.bankR 0 4
  | 0, 5 => s.bankR 0 5
  | 0, 6 => s.bankR 0 6
  | 0, 7 => s.bankR 0 7
  | 0, 8 => s.bankR 0 8
  | 0, 9 => s.bankR 0 9
  | 0, 10 => s.bankR 0 10
  | 0, 11 => s.bankR 0 11
  | 0, 12 => s.bankR 0 12
  | 0, 13 => s.bankR 0 13
  | 0, 14 => s.bankR 0 14
  | 0, 15 => s.bankR 0 15
  | 1, 0 => s.bankR 1 0
  | 1, 1 => s.bankR 1 1
  | 1, 2 => s.bankR 1 2
  | 1, 3 => s.bankR 1 3
  | 1, 4 => s.bankR 1 4
  | 1, 5 => s.bankR 1 5
  | 1, 6 => s.bankR 1 6
  | 1, 7 => s.bankR 1 7
  | 1, 8 => s.bankR 1 8
  | 1, 9 => s.bankR 1 9
  | 1, 10 => s.bankR 1 10
  | 1, 11 => s.bankR 1 11
  | 1, 12 => s.bankR 1 12
  | 1, 13 => s.bankR 1 13
  | 1, 14 => s.bankR 1 14
  | 1, 15 => s.bankR 1 15
  | 2, 0 => s.bankR 2 0
  | 2, 1 => s.bankR 2 1
  | 2, 2 => s.bankR 2 2
  | 2, 3 => s.bankR 2 3
  | 2, 4 => s.bankR 2 4
  | 2, 5 => s.bankR 2 5
  | 2, 6 => s.bankR 2 6
  | 2, 7 => s.bankR 2 7
  | 2, 8 => s.bankR 2 8
  | 2, 9 => s.bankR 2 9
  | 2, 10 => s.bankR 2 10
  | 2, 11 => s.bankR 2 11
  | 2, 12 => s.bankR 2 12
  | 2, 13 => s.bankR 2 13
  | 2, 14 => s.bankR 2 14
  | 2, 15 => s.bankR 2 15
  | 3, 0 => s.bankR 3 0
  | 3, 1 => s.bankR 3 1
  | 3, 2 => s.bankR 3 2
  | 3, 3 => s.bankR 3 3
  | 3, 4 => s.bankR 3 4
  | 3, 5 => s.bankR 3 5
  | 3, 6 => s.bankR 3 6
  | 3, 7 => s.bankR 3 7
  | 3, 8 => s.bankR 3 8
  | 3, 9 => s.bankR 3 9
  | 3, 10 => s.bankR 3 10
  | 3, 11 => s.bankR 3 11
  | 3, 12 => s.bankR 3 12
  | 3, 13 => s.bankR 3 13
  | 3, 14 => s.bankR 3 14
  | 3, 15 => s.bankR 3 15
  | 4, 0 => s.bankR 4 0
  | 4, 1 => s.bankR 4 1
  | 4, 2 => s.bankR 4 2
  | 4, 3 => s.bankR 4 3
  | 4, 4 => s.bankR 4 4
  | 4, 5 => s.bankR 4 5
  | 4, 6 => s.bankR 4 6
  | 4, 7 => s.bankR 4 7
  | 4, 8 => s.bankR 4 8
  | 4, 9 => s.bankR 4 9
  | 4, 10 => s.bankR 4 10
  | 4, 11 => s.bankR 4 11
  | 4, 12 => s.bankR 4 12
  | 4, 13 => s.bankR 4 13
  | 4, 14 => s.bankR 4 14
  | 4, 15 => s.bankR 4 15
  | 5, 0 => s.bankR 5 0
  | 5, 1 => s.bankR 5 1
  | 5, 2 => s.bankR 5 2
  | 5, 3 => s.bankR 5 3
  | 5, 4 => s.bankR 5 4
  | 5, 5 => s.bankR 5 5
  | 5, 6 => s.bankR 5 6
  | 5, 7 => s.bankR 5 7
  | 5, 8 => s.bankR 5 8
  | 5, 9 => s.bankR 5 9
  | 5, 10 => s.bankR 5 10
  | 5, 11 => s.bankR 5 11
  | 5, 12 => s.bankR 5 12
  | 5, 13 => s.bankR 5 13
  | 5, 14 => s.bankR 5 14
  | 5, 15 => s.bankR 5 15
  | 6, 0 => s.bankR 6 0
  | 6, 1 => s.bankR 6 1
  | 6, 2 => s.bankR 6 2
  | 6, 3 => s.bankR 6 3
  | 6, 4 => s.bankR 6 4
  | 6, 5 => s.bankR 6 5
  | 6, 6 => s.bankR 6 6
  | 6, 7 => s.bankR 6 7
  | 6, 8 => s.bankR 6 8
  | 6, 9 => s.bankR 6 9
  | 6, 10 => s.bankR 6 10
  | 6, 11 => s.bankR 6 11
  | 6, 12 => s.bankR 6 12
  | 6, 13 => s.bankR 6 13
  | 6, 14 => s.bankR 6 14
  | 6, 15 => s.bankR 6 15
  | 7, 0 => s.bankR 7 0
  | 7, 1 => s.bankR 7 1
  | 7, 2 => s.bankR 7 2
  | 7, 3 => s.bankR 7 3
  | 7, 4 => s.bankR 7 4
  | 7, 5 => s.bankR 7 5
  | 7, 6 => s.bankR 7 6
  | 7, 7 => s.bankR 7 7
  | 7, 8 => s.bankR 7 8
  | 7, 9 => s.bankR 7 9
  | 7, 10 => s.bankR 7 10
  | 7, 11 => s.bankR 7 11
  | 7, 12 => s.bankR 7 12
  | 7, 13 => s.bankR 7 13
  | 7, 14 => s.bankR 7 14
  | 7, 15 => s.bankR 7 15
  | 8, 0 => s.bankR 8 0
  | 8, 1 => s.bankR 8 1
  | 8, 2 => s.bankR 8 2
  | 8, 3 => s.bankR 8 3
  | 8, 4 => s.bankR 8 4
  | 8, 5 => s.bankR 8 5
  | 8, 6 => s.bankR 8 6
  | 8, 7 => s.bankR 8 7
  | 8, 8 => s.bankR 8 8
  | 8, 9 => s.bankR 8 9
  | 8, 10 => s.bankR 8 10
  | 8, 11 => s.bankR 8 11
  | 8, 12 => s.bankR 8 12
  | 8, 13 => s.bankR 8 13
  | 8, 14 => s.bankR 8 14
  | 8, 15 => s.bankR 8 15
  | 9, 0 => s.bankR 9 0
  | 9, 1 => s.bankR 9 1
  | 9, 2 => s.bankR 9 2
  | 9, 3 => s.bankR 9 3
  | 9, 4 => s.bankR 9 4
  | 9, 5 => s.bankR 9 5
  | 9, 6 => s.bankR 9 6
  | 9, 7 => s.bankR 9 7
  | 9, 8 => s.bankR 9 8
  | 9, 9 => s.bankR 9 9
  | 9, 10 => s.bankR 9 10
  | 9, 11 => s.bankR 9 11
  | 9, 12 => s.bankR 9 12
  | 9, 13 => s.bankR 9 13
  | 9, 14 => s.bankR 9 14
  | 9, 15 => s.bankR 9 15
  | 10, 0 => s.bankR 10 0
  | 10, 1 => s.bankR 10 1
  | 10, 2 => s.bankR 10 2
  | 10, 3 => s.bankR 10 3
  | 10, 4 => s.bankR 10 4
  | 10, 5 => s.bankR 10 5
  | 10, 6 => s.bankR 10 6
  | 10, 7 => s.bankR 10 7
  | 10, 8 => s.bankR 10 8
  | 10, 9 => s.bankR 10 9
  | 10, 10 => s.bankR 10 10
  | 10, 11 => s.bankR 10 11
  | 10, 12 => s.bankR 10 12
  | 10, 13 => s.bankR 10 13
  | 10, 14 => s.bankR 10 14
  | 10, 15 => s.bankR 10 15
  | _, _ => 0

/-- The units of the blocks at the endpoint `e`: digit `b` is at the distance
`(Y0 + b·D - e) mod 2049`. -/
def unitsAt (e : Nat) :=
  let c := (s.Y0+2049-e) % 2049
  (s.bankAt ((decodeS e).1) (c % s.D) >>> ((c / s.D)*s.w)) % 2^(s.S*s.w)

def coef (e : Nat) : Nat × Nat :=
  let a := baseS (decodeS e).1 (decodeS e).2 s.p
  (upw (a.1*2^s.shift) a.2, upw (a.1*2^s.shift) (a.2*s.Q))

/-- `Σ_b U_b · (digit b of every entry of X)`, with `U_b` digit `b` of `U`. -/
def digitSum (X U rep : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | b+1, acc => digitSum X U rep b
      (acc + ((U >>> (b*s.w)) &&& (2^s.w-1)) * (X &&& (((2^s.w-1) <<< (b*s.w)) * rep)))

/-- The fee of the tile `e` on the `n` entries of `X`. -/
def costRow (e n X : Nat) : Nat :=
  cond (Nat.ble s.m (decodeS e).1)
    (roundUp s.w (n*s.S) (s.work+10) s.shift
      ((s.coef e).1*X + (s.coef e).2*s.digitSum X (s.unitsAt e) (ones s.VW n) s.S 0))
    0

/-- The packed prefix sums of the `n` entries of `Y`. -/
def prefixSums (n Y : Nat) := (Y*ones s.VW n) % 2^(n*s.VW)

def step (st : St) (e : Nat) : St :=
  let lo := start e - s.g
  let n := e - lo
  let X := s.gather lo n st.rows 0
  let C := s.prefixSums n (s.costRow e n X)
  let tot := s.entry (n-1) C
  ⟨⟨e, lo, tot, C⟩ :: st.rows,
    st.ok && guardL s.w (n*s.S) s.work X && guardL s.w s.S s.len (s.unitsAt e) &&
      Nat.ble ((s.coef e).1 + (s.coef e).2*(2^s.len-1)) (2^(s.shift+10)),
    cond (Nat.ble s.Y0 e && Nat.blt e (s.Y0+s.S*s.D))
      ((cond (Nat.beq e 0) s.scale 0 + ((tot >>> (((e-s.Y0)/s.D)*s.w)) &&& (2^s.w-1))) :: st.out)
      st.out⟩

def run : Nat → St
  | 0 => ⟨[], true, []⟩
  | n+1 => s.step (run n) n

/-- `Area.unitBound` of `Uniform2754IncompleteAreaWindowCheck`: a bound for the units at level `j`. -/
def unitBound (j : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => unitBound j i + (s.L*2^i+1)*(areaQuot j i+1)*(s.I j i+s.E j i)

/-- The bounds the bridge needs that do not depend on the row. -/
def staticOK : Bool :=
  (List.range 11).all (fun j => Nat.blt (s.unitBound j s.h) (2^s.w))

/-- The sweep passes its digit bounds and its outputs, newest first, are `outs`. -/
def check (outs : List Nat) : Bool :=
  let st := s.run (s.top+1)
  s.staticOK && st.ok && st.out == outs

/-- Sweep `k` of a side: its blocks are anchored at `(k·S + b)·D`. -/
def side (k : Nat) : Sweep :=
  { s with Y0 := k*s.S*s.D, top := min (k*s.S*s.D + s.S*s.D) 2048 - 1 }

/-- The output at stop `y` of the side whose sweep `k` has outputs `outs k`. -/
def val (outs : Nat → List Nat) (y : Nat) : Nat :=
  (outs (y/s.D/s.S)).getD ((s.side (y/s.D/s.S)).top - y) 0

/-- The bill over the first `n` starts: left output at `y` times right output at `2048 - y - L`. -/
def billSum (r : Sweep) (oL oR : Nat → List Nat) (L : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => billSum r oL oR L n + s.val oL n * r.val oR (2048-n-L)

end Sweep
end Uniform2754.SideEval.Wide.Fwd
