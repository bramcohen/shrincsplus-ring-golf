import Uniform2752FinalPProductRankCertCore

/-! Statement and proofs; built by the lead before landing.

New module, data only, no theorems. `stepKF` computes the same packed state as `stepK`. Multiplying
by a packed trinomial `c00 + c01·2^B + c10·2^(16B)` is done with two shifts and three small products
instead of one full product. It is used only inside the `eval%` of the D modules (`SK_*`), whose
entries are used only through the kernel-checked equalities `foldK_*` stated with `stepK`. So
nothing depends on `stepKF` agreeing with `stepK`: if it did not, those checks would fail.

`FastLit` (scoped, opened only around those `eval%`s) makes `eval%` write numerals as
`Int.ofNat n` / `Int.negSucc n` and raw `Nat` literals instead of `OfNat.ofNat` terms, which the
kernel checks faster. The values are the same numbers. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

/-- `x · 2^k`. -/
def shlI (x : Int) (k : Nat) : Int :=
  match x with
  | .ofNat n => .ofNat (n <<< k)
  | .negSucc n => -(.ofNat ((n + 1) <<< k))

/-- `p · (c00 + c01·2^B + c10·2^(16B))`, i.e. `p · triK (2^B) (2^(16B)) c`. -/
def mulTriF (B : Nat) (c : Int × Int × Int) (p : Int) : Int :=
  c.2.2 * p + shlI (c.2.1 * p) B + shlI (c.1 * p) (16 * B)

def powTriF (B : Nat) (c : Int × Int × Int) : Nat → Int → Int
  | 0, p => p
  | n + 1, p => powTriF B c n (mulTriF B c p)

def buildBasesF (B : Nat) (useMarked : Bool) (targetM : Nat) (f : Int × Int × Int)
    (sl : (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int)) : List Int :=
  if !useMarked then [powTriF B f targetM 1]
  else
    let ent := powTriF B f (targetM - 1) 1
    [mulTriF B f ent, mulTriF B sl.1 ent, mulTriF B sl.2.1 ent, mulTriF B sl.2.2.1 ent,
     mulTriF B sl.2.2.2 ent]

def totTowerF (B : Nat) (c : Int × Int × Int) (cs : Int) (kLo : Nat) : Nat → Nat → Int → List Int
  | 0, kCur, p => if kLo ≤ kCur then [cs * p] else []
  | rem + 1, kCur, p =>
      let rest := totTowerF B c cs kLo rem (kCur + 1) (mulTriF B c p)
      if kLo ≤ kCur then cs * p :: rest else rest

def shfTowerF (B : Nat) (c : Int × Int × Int) (sgn : Int) (kLo : Nat) : Nat → Nat → Int → List Int
  | 0, kCur, p => if kLo ≤ kCur then [if kCur == 0 then 0 else sgn * p] else []
  | rem + 1, kCur, p =>
      let rest := shfTowerF B c sgn kLo rem (kCur + 1) (mulTriF B c p)
      if kLo ≤ kCur then (if kCur == 0 then 0 else sgn * p) :: rest else rest

def groupStepF (B : Nat) (useMarked : Bool) (targetM kLo kHi : Nat) (M : List (List Int))
    (wd : Int × SlotData) : List (List Int) :=
  if wd.1 == 0 then M
  else addBasisK M ((buildBasesF B useMarked targetM wd.2.2.1 wd.2.2.2).map fun p0 =>
    shfTowerF B wd.2.1 wd.1 kLo kHi 0 p0)

/-- `stepK (2^Bt) (2^(16·Bt)) (2^Bs) (2^(16·Bs))`, computed with shifts. -/
def stepKF (Bt Bs : Nat) (sh targetM kLo kHi : Nat) (s : StK) (pt : Corner) : StK :=
  let N := shapeRadix sh
  let st := shapeStart sh
  let useMarked := useMarkedOf sh targetM
  let numBases := if useMarked then 5 else 1
  let initBases : List (List Int) := List.replicate numBases (List.replicate (kHi + 1 - kLo) 0)
  let d0 := slotPolysCorner N st pt 0 1
  let gs := maskGroups N st pt (masksOf sh targetM)
  let tot' := if pt.cs == 0 then s.1.1
    else addBasisK s.1.1 ((buildBasesF Bt useMarked targetM d0.2.1 d0.2.2).map fun p0 =>
      totTowerF Bt d0.1 pt.cs kLo kHi 0 p0)
  let lt' := if pt.cs == 0 then s.2.1
    else s.2.1 + pt.cs.natAbs * baseBound useMarked targetM d0.2.1 d0.2.2 * towerFactor d0.1 kHi
  let shf' := if pt.cf == 0 || kHi == 0 then s.1.2
    else addBasisK s.1.2 ((gs.foldl (groupStepF Bs useMarked targetM kLo kHi) initBases).map
      fun tw => tw.map (Int.mul pt.cf))
  let ls' := if pt.cf == 0 || kHi == 0 then s.2.2
    else s.2.2 + pt.cf.natAbs * gs.foldl (groupBound useMarked targetM kHi) 0
  ((tot', shf'), (lt', ls'))

namespace FastLit
open Lean

/-- Numerals as `Int.ofNat n` / `Int.negSucc n` on raw literals. -/
scoped instance (priority := high) intToExpr : ToExpr Int where
  toTypeExpr := .const ``Int []
  toExpr i := match i with
    | .ofNat n => mkApp (.const ``Int.ofNat []) (mkRawNatLit n)
    | .negSucc n => mkApp (.const ``Int.negSucc []) (mkRawNatLit n)

/-- Raw `Nat` literals. -/
scoped instance (priority := high) natToExpr : ToExpr Nat where
  toTypeExpr := .const ``Nat []
  toExpr n := mkRawNatLit n

end FastLit

end Uniform2754.ChainDetailed.Product.RankCert
