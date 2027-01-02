import Uniform2754PairedHighBatch

/-!
Kernel-only polynomial and adjoint `stepH15` evaluator for `PairedHigh` broad
stage verification (`Step9..Step2`, `StepU16..StepU64`, and `MediumStep*`).

Replaces the `1,620,600`-bit `slab * forward` big-integer convolution inside
`sharedCharge` (`7 ≤ k + d`) with degree-`≤ d` polynomial coefficients
(`< 2^620`) dotted against `stepH15`-iterated dual gain lists (`< 2^510`),
while hoisting `broadMass n R 0`, `uvPowsDesc`, `buildClaimsAux`, and `buildH0`
strictly across each `runHit` slice. Zero Mathlib imports.
-/

namespace Alias29.PairLite.Tape.P2Kernel
open FastRows

/-- Force `x` to WHNF (`LitVal.natVal`) and `xs` to spine WHNF so no lazy
expression thunks accumulate inside polynomial or dual-gain lists. -/
def strictCons (x : Nat) (xs : List Nat) : List Nat :=
  canon x fun v =>
    match xs with
    | [] => [v]
    | y :: ys => v :: y :: ys

/-- Force a strict `List Nat` to WHNF before passing it into continuation `k`. -/
def forceList {α : Type} (p : List Nat) (k : List Nat → α) : α :=
  match p with
  | [] => k []
  | x :: xs => k (x :: xs)

/-- Force a list-of-polynomials spine to WHNF when prepending `p`. -/
def strictPolyListCons (p : List Nat) (ps : List (List Nat)) : List (List Nat) :=
  forceList p fun pv =>
    match ps with
    | [] => [pv]
    | q :: qs => pv :: q :: qs

/-- Force a list of `(c0, c1, c2)` claim triples to spine WHNF when prepending `x`. -/
def strictTripleCons (x : List Nat × List Nat × List Nat)
    (xs : List (List Nat × List Nat × List Nat)) :
    List (List Nat × List Nat × List Nat) :=
  match xs with
  | [] => [x]
  | y :: ys => x :: y :: ys

def polyAdd : List Nat → List Nat → List Nat
  | [], q => q
  | a :: as, [] => a :: as
  | a :: as, b :: bs => strictCons (a + b) (polyAdd as bs)

def polySub : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: as, [] => a :: as
  | a :: as, b :: bs => strictCons (a - b) (polySub as bs)

def polyScale (k : Nat) : List Nat → List Nat
  | [] => []
  | a :: as => strictCons (k * a) (polyScale k as)

def polyMul : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: as, q => polyAdd (polyScale a q) (strictCons 0 (polyMul as q))

def polyPow (p : List Nat) : Nat → List Nat
  | 0 => [1]
  | n + 1 => polyMul p (polyPow p n)

def polyDot : List Nat → List Nat → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => a * b + polyDot as bs

def slotPoly (v : Bool) (j : Nat) : List Nat :=
  let base := if v then 0 else 32
  if j = 0 then [base + 30, 2]
  else if j = 1 then [base + 28, 4]
  else if j = 2 then [base + 24, 8]
  else [base + 16, 16]

def activePoly (start : Nat) (v : Bool) (j : Nat) : List Nat :=
  if j < start then [] else slotPoly v j

def askPoly (start : Nat) (v : Bool) (s : Bool) (j : Nat) : List Nat :=
  if s then
    if j < start then [] else polyScale 128 (polyAdd [16] (slotPoly v j))
  else [2]

def uvPoly (start : Nat) (v : Bool) : List Nat :=
  polyAdd
    (polyAdd (activePoly start v 0) (activePoly start v 1))
    (polyAdd (activePoly start v 2) (activePoly start v 3))

/-- Descending power table `[uv^maxD, uv^(maxD - 1), ..., uv^0]`. -/
def uvPowsDesc (uv : List Nat) : Nat → List (List Nat)
  | 0 => [[1]]
  | m + 1 =>
    let prev := uvPowsDesc uv m
    let head := match prev with | [] => [1] | p :: _ => p
    strictPolyListCons (polyMul uv head) prev

def polyListAt : List (List Nat) → Nat → List Nat
  | [], _ => []
  | p :: _, 0 => p
  | _ :: ps, i + 1 => polyListAt ps i

/-- Direct polynomial form of `Bare.charge start d 0 true v X i a c r`. -/
def chargePoly (start d : Nat) (v i a c r : Bool) : List Nat :=
  let h := (if i then 2 else 0) + (if a then 2 else 0)
  let l := (if c then 2 else 0) + (if r then 2 else 0)
  let fee := fall d (l + h)
  if fee = 0 then []
  else if (i && decide (0 < start)) || (a && decide (1 < start)) ||
      (c && decide (2 < start)) || (r && decide (3 < start)) then []
  else
    let seats :=
      polyMul (askPoly start v i 0)
        (polyMul (askPoly start v a 1)
          (polyMul (askPoly start v c 2) (askPoly start v r 3)))
    let free := polyPow (uvPoly start v) (d - (l + h))
    polyScale fee (polyMul free seats)

/-- Cached-power version of `chargePoly` reading `(U + V)^(d - (l + h))` from `pows`. -/
def chargePolyCached (pows : List (List Nat)) (maxD start d : Nat) (v i a c r : Bool) :
    List Nat :=
  let h := (if i then 2 else 0) + (if a then 2 else 0)
  let l := (if c then 2 else 0) + (if r then 2 else 0)
  let fee := fall d (l + h)
  if fee = 0 then []
  else if (i && decide (0 < start)) || (a && decide (1 < start)) ||
      (c && decide (2 < start)) || (r && decide (3 < start)) then []
  else
    let seats :=
      polyMul (askPoly start v i 0)
        (polyMul (askPoly start v a 1)
          (polyMul (askPoly start v c 2) (askPoly start v r 3)))
    let free := polyListAt pows (maxD - (d - (l + h)))
    polyScale fee (polyMul free seats)

/-- Direct polynomial form of `Bare.claim start d 0 true X i tag`. -/
def claimPoly (start d : Nat) (i : Bool) (tag : Nat) : List Nat :=
  let f := fun a c r =>
    let z := fun v => chargePoly start d v i a c r
    if i || a || c || r then (if tag = 2 then polyAdd (z false) (z true) else [])
    else if tag = 0 then polyScale 8 (z true)
    else if tag = 1 then polyScale 4 (polySub (z false) (z true))
    else []
  polyAdd
    (polyAdd (polyAdd (f true true true) (f true true false))
      (polyAdd (f true false true) (f true false false)))
    (polyAdd (polyAdd (f false true true) (f false true false))
      (polyAdd (f false false true) (f false false false)))

/-- Cached-power polynomial form of `Bare.claim start d 0 true X i tag`. -/
def claimPolyCached (powsT powsF : List (List Nat)) (maxD start d : Nat)
    (i : Bool) (tag : Nat) : List Nat :=
  let f := fun a c r =>
    let z := fun v => chargePolyCached (if v then powsT else powsF) maxD start d v i a c r
    if i || a || c || r then (if tag = 2 then polyAdd (z false) (z true) else [])
    else if tag = 0 then polyScale 8 (z true)
    else if tag = 1 then polyScale 4 (polySub (z false) (z true))
    else []
  polyAdd
    (polyAdd (polyAdd (f true true true) (f true true false))
      (polyAdd (f true false true) (f true false false)))
    (polyAdd (polyAdd (f false true true) (f false true false))
      (polyAdd (f false false true) (f false false false)))

def buildClaimsAux (powsT powsF : List (List Nat)) (maxD start : Nat) (i : Bool) :
    Nat → Nat → List (List Nat × List Nat × List Nat)
  | 0, _ => []
  | rem + 1, d =>
    forceList (claimPolyCached powsT powsF maxD start d i 0) fun c0 =>
    forceList (claimPolyCached powsT powsF maxD start d i 1) fun c1 =>
    forceList (claimPolyCached powsT powsF maxD start d i 2) fun c2 =>
      strictTripleCons (c0, c1, c2) (buildClaimsAux powsT powsF maxD start i rem (d + 1))

def capGainAt (B : Rates) (f' tag s : Nat) : Nat :=
  let g := reducedGain B f'
  g false tag s + g true tag s

def buildH0Aux (B : Rates) (f' tag : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | rem + 1, s => strictCons (capGainAt B f' tag s) (buildH0Aux B f' tag rem (s + 1))

def buildH0 (B : Rates) (f L tag : Nat) : List Nat :=
  buildH0Aux B (if f = 2 then 1 else f) tag (L + 1) 0

def stepH15 (h : List Nat) : List Nat :=
  polyAdd (polyScale 15 h) h.tail

def iterStepH15 : Nat → List Nat → List Nat
  | 0, h => h
  | k + 1, h => forceList (stepH15 h) fun h' => iterStepH15 k h'

def scalarChargeAt (u b : Nat) (B : Rates) (c0 c1 c2 hk0 hk1 hk2 : List Nat)
    (f k d : Nat) : Nat :=
  if k + d < 7 then sharedCharge registered u b B true f k d
  else
    let total := polyDot c0 hk0 + polyDot c1 hk1 + polyDot c2 hk2
    roundUp total (8 * 16 ^ (k + d + 1))

def sumBroadClaims (u b : Nat) (B : Rates) (hk0 hk1 hk2 : List Nat)
    (f k n R : Nat) : Nat → Nat → Nat → List (List Nat × List Nat × List Nat) → Nat
  | 0, _, _, _ => 0
  | cnt + 1, d, remM, cs =>
    let (c0, c1, c2, cs') :=
      match cs with
      | [] => ([], [], [], [])
      | (x0, x1, x2) :: rest => (x0, x1, x2, rest)
    let w := remM % R
    let ch := if w = 0 then 0 else w * scalarChargeAt u b B c0 c1 c2 hk0 hk1 hk2 f k d
    ch * 2048 ^ (n - d) +
      sumBroadClaims u b B hk0 hk1 hk2 f k n R cnt (d + 1) (remM / R) cs'

def scalarBroadAt (u b q : Nat) (B : Rates)
    (claims : List (List Nat × List Nat × List Nat))
    (hk0 hk1 hk2 : List Nat) (f k : Nat) : Nat :=
  let n := q - k
  let R := 1 + broadMass n 1 1
  canon R fun Rv =>
  canon (broadMass n Rv 0) fun Mv =>
    roundUp (sumBroadClaims u b B hk0 hk1 hk2 f k n Rv (n + 1) 0 Mv claims) (2048 ^ n)

def scalarBroad (u b q : Nat) (B : Rates) (f k : Nat) : Nat :=
  let L := max q k
  let maxD := q - k
  let st := starts u b
  let i := decide (f = 2)
  let powsT := uvPowsDesc (uvPoly st true) maxD
  let powsF := uvPowsDesc (uvPoly st false) maxD
  let claims := buildClaimsAux powsT powsF maxD st i (maxD + 1) 0
  forceList (iterStepH15 k (buildH0 B f L 0)) fun hk0 =>
  forceList (iterStepH15 k (buildH0 B f L 1)) fun hk1 =>
  forceList (iterStepH15 k (buildH0 B f L 2)) fun hk2 =>
    scalarBroadAt u b q B claims hk0 hk1 hk2 f k

def scalarRunHitLoop (u b q : Nat) (B : Rates)
    (claims : List (List Nat × List Nat × List Nat))
    (z f : Nat) : Nat → Nat → List Nat → List Nat → List Nat → Bool
  | 0, _, _, _, _ => true
  | rem + 1, k, hk0, hk1, hk2 =>
    decide (scalarBroadAt u b q B claims hk0 hk1 hk2 f k = read z f k) &&
      match rem with
      | 0 => true
      | _ + 1 =>
        forceList (stepH15 hk0) fun hk0' =>
        forceList (stepH15 hk1) fun hk1' =>
        forceList (stepH15 hk2) fun hk2' =>
          scalarRunHitLoop u b q B claims z f rem (k + 1) hk0' hk1' hk2'

def scalarRunHit (u b q : Nat) (B : Rates) (z lo n f : Nat) : Bool :=
  if n = 0 then true
  else
    let L := max q (lo + n - 1)
    let maxD := q - lo
    let st := starts u b
    let i := decide (f = 2)
    let powsT := uvPowsDesc (uvPoly st true) maxD
    let powsF := uvPowsDesc (uvPoly st false) maxD
    let claims := buildClaimsAux powsT powsF maxD st i (maxD + 1) 0
    forceList (iterStepH15 lo (buildH0 B f L 0)) fun hk0 =>
    forceList (iterStepH15 lo (buildH0 B f L 1)) fun hk1 =>
    forceList (iterStepH15 lo (buildH0 B f L 2)) fun hk2 =>
      scalarRunHitLoop u b q B claims z f n lo hk0 hk1 hk2

end Alias29.PairLite.Tape.P2Kernel
