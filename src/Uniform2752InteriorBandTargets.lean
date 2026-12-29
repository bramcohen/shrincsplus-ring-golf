import Mathlib.Algebra.Order.Field.Rat
import Uniform2752InteriorBandValue

/-! Named targets for the interior band value. Statements only; nothing here is
proved yet.

`Uniform2752InteriorBandValue.value` rounds every block vector up to a multiple of
its denominator. `ratValue` is the same recursion over `ℚ` with exact division
in place of rounding up. The interface between the physical schedule and the
kernel certificates is split into three statements:

* `RecurTarget`: the exact recursion is at most the rounded one. This holds for
  any nonnegative inputs because each rounded vector bounds the exact one and
  the recursion is monotone. It is the recursion-premise side (opus-g1).
* `EntryTarget phys`: every physical transition weight `phys b f c e` that a
  schedule path can take through entry `e` of row `c` of the plain block matrix
  at block index `b` and flag `f` is at most the entry's weights over the
  block's denominator (bramcohen-w2 supplies `phys`).
* `MixTarget H`: the physical first-date weights `H f c d` are at most the
  mixing rows over the front denominator (bramcohen-w2 supplies `H`).

A band's certificate then reads `value ... ≤ xOf ...` by `decide +kernel`, and
the schedule average is at most `ratValue ... / (u^q * 2^200)`. -/

namespace Uniform2752InteriorBandTargets
open Uniform2752InteriorBandValue

/-- `ratValue` vectors: pairs over `ℚ`. -/
abbrev QVec := List (ℚ × ℚ)
abbrev QFlags := List (Nat × QVec)
abbrev QChanges := List (Nat × QFlags)

def qlookup (V : QFlags) (f : Nat) : Option QVec := (V.find? (fun p => p.1 == f)).map (·.2)

def qat (v : QVec) (h : Nat) : ℚ × ℚ := v.getD h (0, 0)

def qadvRow (left right : QVec) (row : List Entry) : ℚ × ℚ :=
  row.foldl
    (fun acc e =>
      let l := qat left e.h
      let r := qat right e.h
      let new := (e.x : ℚ) * l.1 + e.y * r.1 + e.z * max l.1 r.1
      (acc.1 + e.a * l.1 + e.b * r.1 + e.t * max l.1 r.1 + new,
       acc.2 + e.a * l.2 + e.b * r.2 + e.t * max l.2 r.2 + new))
    (0, 0)

def qadvance (op : Op) (V : QFlags) (f : Nat) : QVec :=
  let left := (qlookup V (2 * f % 8)).getD []
  let right := (qlookup V ((2 * f + 1) % 8)).getD left
  op.map (qadvRow left right)

def qscale (den : Nat) (v : QVec) : QVec := v.map fun p => (p.1 / den, p.2 / den)

def qmixRow (extra : List (Nat × QVec)) (c : Nat) (mix : List Nat) : ℚ × ℚ :=
  extra.foldl
    (fun acc dv =>
      let p := qat dv.2 c
      let w : ℚ := mix.getD dv.1 0
      (acc.1 + p.1 * w, acc.2 + p.2 * w))
    (0, 0)

def qaddChange (Z : QChanges) (d f : Nat) (v : QVec) : QChanges :=
  match Z.find? (fun p => p.1 == d) with
  | some _ => Z.map fun p => if p.1 == d then (p.1, p.2 ++ [(f, v)]) else p
  | none => Z ++ [(d, [(f, v)])]

def qflagStep (den front : Nat) (V : QFlags) (Z : QChanges) (first : Bool) (fi : FlagIn) :
    QVec × List (Nat × QVec) :=
  let a := qadvance fi.plain V fi.f
  let extra := Z.map (fun dz => (dz.1, qadvance fi.plain dz.2 fi.f)) ++
    fi.locals.map (fun dop => (dop.1, qadvance dop.2 V fi.f))
  if first then
    let all := (0, a) :: extra
    (qscale (den * front) ((fi.mix.zipIdx).map fun p => qmixRow all p.2 p.1), [])
  else
    (qscale den a, extra.map fun dv => (dv.1, qscale den dv.2))

def qblockStep (den front : Nat) (st : QFlags × QChanges) (B : BlockIn) : QFlags × QChanges :=
  B.flags.foldl
    (fun acc fi =>
      let r := qflagStep den front st.1 st.2 B.first fi
      (acc.1 ++ [(fi.f, r.1)], r.2.foldl (fun Z dv => qaddChange Z dv.1 fi.f dv.2) acc.2))
    ([], [])

def qvec (v : Vec) : QVec := v.map fun p => ((p.1 : ℚ), (p.2 : ℚ))

/-- The exact rational band value: `value` with exact division in place of
rounding up at every block. -/
def ratValue (den front : Nat) (T0 T4 : Vec) (blocks : List BlockIn) (initial : List Nat) : ℚ :=
  let st := blocks.foldl (qblockStep den front) ([(0, qvec T0), (4, qvec T4)], [])
  (initial.zip ((qlookup st.1 0).getD [])).foldl (fun s p => s + (p.1 : ℚ) * p.2.2) 0

/-- (i) The exact recursion is at most the rounded one. -/
def RecurTarget (den front : Nat) (T0 T4 : Vec) (blocks : List BlockIn) (initial : List Nat) :
    Prop :=
  ∃ x, value den front T0 T4 blocks initial = some x ∧
    ratValue den front T0 T4 blocks initial ≤ x

/-- (ii) Entry bounds: `phys b f c e` is the physical weight of the transitions
through entry `e` of row `c` of the plain matrix of flag `f` at the `b`-th block
of the list, as a fraction of the value units. -/
def EntryTarget (den : Nat) (blocks : List BlockIn) (phys : Nat → Nat → Nat → Entry → ℚ) : Prop :=
  ∀ b, ∀ B ∈ blocks[b]?, ∀ fi ∈ B.flags, ∀ c, ∀ row ∈ fi.plain[c]?, ∀ e ∈ row,
    phys b fi.f c e ≤ ((e.a + e.b + e.t + e.x + e.y + e.z : Nat) : ℚ) / den

/-- (iii) Mixing bounds at the first-date block: `H f c d` is the physical
first-date weight of change `d` from count `c` under flag `f`. -/
def MixTarget (front : Nat) (blocks : List BlockIn) (H : Nat → Nat → Nat → ℚ) : Prop :=
  ∀ B ∈ blocks, B.first = true → ∀ fi ∈ B.flags, ∀ c, ∀ row ∈ fi.mix[c]?, ∀ d,
    H fi.f c d ≤ ((row.getD d 0 : Nat) : ℚ) / front

end Uniform2752InteriorBandTargets
