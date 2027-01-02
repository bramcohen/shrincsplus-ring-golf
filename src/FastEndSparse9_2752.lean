import Alias29PinAllCore
import Mathlib.Tactic.Eval

/-! Sparse precomputed evaluator for `Alias29.FastEnd.evaluate k j 9 d X`.

Hoists `projectAll 9` and `packed 9` once, extracts the nonzero cells of `b = 9`
into `cells9` grouped by degree `d ∈ 0..4`, and proves structurally for all
`k j d X : Nat` that `evaluate k j 9 d X = fastEvaluate9 k j d X`. -/
namespace Alias29.FastEnd
open FastRows Alphabet

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

structure Cell9 where
  c : Nat
  d : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
deriving DecidableEq, Repr

private def cell9ToExpr (x : Cell9) : Lean.Expr :=
  Lean.mkAppN (.const ``Cell9.mk [])
    #[Lean.mkRawNatLit x.c, Lean.mkRawNatLit x.d,
      Lean.mkRawNatLit x.a1, Lean.mkRawNatLit x.a2,
      Lean.mkRawNatLit x.a3, Lean.mkRawNatLit x.a4]

instance : Lean.ToExpr Cell9 where
  toExpr := cell9ToExpr
  toTypeExpr := .const ``Cell9 []

/-- Hoisted `projectAll 9` (evaluated once instead of per `(x, y, z, w)`). -/
def proj9 : Nat := eval% (projectAll 9)

theorem proj9_eq : projectAll 9 = proj9 := by decide +kernel

/-- Hoisted `packed 9` (evaluated once instead of per `cnt 9` call). -/
def pack9 : Nat := eval% (packed 9)

theorem pack9_eq : packed 9 = pack9 := by decide +kernel

def fastMassP (p x y z w : Nat) : Nat :=
  (((p >>> (1600 * (z + 10 * w))) % (2 ^ 1600)) >>> (16 * (x + 10 * y))) % 65536

private theorem fastMass9_eq (x y z w : Nat) :
    fastMass 9 x y z w = fastMassP proj9 x y z w := by
  simp only [fastMass, projChunk, fastMassP, proj9_eq]

def cntP (pk x y z w : Nat) : Nat :=
  if x * y * z * w = 0 then 0 else
  (((pk >>> (6936 * ((z - 1) + 17 * (w - 1)))) % (2 ^ 6936)) >>>
    (24 * ((x - 1) + 17 * (y - 1)))) % R

private theorem cnt9_eq (x y z w : Nat) :
    cnt 9 x y z w = cntP pack9 x y z w := by
  simp only [cnt, chunk, cntP, pack9_eq]

def fieldsP (pk x y z w : Nat) : Nat × Nat × Nat × Nat :=
  let n := cap 9 + 1
  (8 * ((if n ≤ x then cntP pk n n n n else 0)) + (
    4 * ((if n ≤ y then cntP pk x n n n else 0)) + (
    2 * ((if n ≤ z then cntP pk x y n n else 0)) + (
    1 * ((if n ≤ w then cntP pk x y z n else 0)) + (
    0)))),
   1 * (cntP pk x y z w),
   8 * ((if n ≤ x then cntP pk n n n n else 0)) + (
    8 * ((if n ≤ y then cntP pk n n n n else 0)) + (
    8 * ((if n ≤ z then cntP pk n n n n else 0)) + (
    8 * ((if n ≤ w then cntP pk n n n n else 0)) + (
    8 * (cntP pk x n n n) + (
    8 * (cntP pk n y n n) + (
    8 * (cntP pk n n z n) + (
    8 * (cntP pk n n n w) + (
    4 * ((if n ≤ y then cntP pk n n n n else 0)) + (
    2 * ((if n ≤ z then cntP pk n y n n else 0)) + (
    1 * ((if n ≤ w then cntP pk n y z n else 0)) + (
    4 * ((if n ≤ z then cntP pk n n n n else 0)) + (
    2 * ((if n ≤ w then cntP pk n n z n else 0)) + (
    4 * ((if n ≤ w then cntP pk n n n n else 0)) + (
    0)))))))))))))),
   1 * (cntP pk n y z w) + (
    2 * (cntP pk n n z w) + (
    4 * (cntP pk n n n w) + (
    8 * (cntP pk n n n n) + (
    0)))))

private theorem fields9_eq (x y z w : Nat) :
    fields 9 x y z w = fieldsP pack9 x y z w := by
  simp only [fields, fieldsP, cnt9_eq]

def cellOf (p pk x y z w : Nat) : Option Cell9 :=
  let c := fastMassP p x y z w
  if c = 0 then none
  else
    let a := fieldsP pk x y z w
    some ⟨c, degree 9 x y z w, a.1, a.2.1, a.2.2.1, a.2.2.2⟩

def collectW (p pk x y z : Nat) : Nat → List Cell9
  | 0 => []
  | w + 1 =>
    match cellOf p pk x y z w with
    | none => collectW p pk x y z w
    | some cell => cell :: collectW p pk x y z w

def collectZ (p pk x y : Nat) : Nat → List Cell9
  | 0 => []
  | z + 1 => collectZ p pk x y z ++ collectW p pk x y z 10

def collectY (p pk x : Nat) : Nat → List Cell9
  | 0 => []
  | y + 1 => collectY p pk x y ++ collectZ p pk x y 10

def collectX (p pk : Nat) : Nat → List Cell9
  | 0 => []
  | x + 1 => collectX p pk x ++ collectY p pk x 10

def evalCell (k j d X : Nat) (cell : Cell9) : Int :=
  if cell.d = d then
    (cell.c : Int) * (((cell.a1 + cell.a2 * X) ^ k * (cell.a3 + cell.a4 * X) ^ j : Nat) : Int)
  else 0

def evalCells (k j d X : Nat) : List Cell9 → Int
  | [] => 0
  | cell :: rest => evalCell k j d X cell + evalCells k j d X rest

private theorem evalCells_append (k j d X : Nat) (xs ys : List Cell9) :
    evalCells k j d X (xs ++ ys) = evalCells k j d X xs + evalCells k j d X ys := by
  induction xs with
  | nil => simp [evalCells]
  | cons a tl ih => simp [evalCells, ih, Int.add_assoc]

private theorem term_eq_evalCell (k j d X x y z w : Nat) :
    (fastMassP proj9 x y z w : Int) * fieldVal k j 9 d X x y z w =
      evalCell k j d X
        ⟨fastMassP proj9 x y z w, degree 9 x y z w,
          (fieldsP pack9 x y z w).1, (fieldsP pack9 x y z w).2.1,
          (fieldsP pack9 x y z w).2.2.1, (fieldsP pack9 x y z w).2.2.2⟩ := by
  by_cases hd : degree 9 x y z w = d <;> simp [fieldVal, fields9_eq, evalCell, hd]

private theorem evalCells_collectW (k j d X x y z m : Nat) :
    total (fun w =>
      let c := fastMass 9 x y z w
      if c = 0 then 0 else (c : Int) * fieldVal k j 9 d X x y z w) m =
    evalCells k j d X (collectW proj9 pack9 x y z m) := by
  induction m with
  | zero => rfl
  | succ w ih =>
    rw [FastRows.total.eq_2, collectW.eq_2, ih]
    simp only [cellOf, fastMass9_eq]
    by_cases hc : fastMassP proj9 x y z w = 0
    · simp only [hc, ite_true, Int.add_zero]
    · simp only [hc, ite_false, evalCells]
      rw [Int.add_comm, term_eq_evalCell]

private theorem evalCells_collectZ (k j d X x y m : Nat) :
    total (fun z => total (fun w =>
      let c := fastMass 9 x y z w
      if c = 0 then 0 else (c : Int) * fieldVal k j 9 d X x y z w) 10) m =
    evalCells k j d X (collectZ proj9 pack9 x y m) := by
  induction m with
  | zero => rfl
  | succ z ih =>
    rw [FastRows.total.eq_2, collectZ.eq_2, evalCells_append, ih, evalCells_collectW]

private theorem evalCells_collectY (k j d X x m : Nat) :
    total (fun y => total (fun z => total (fun w =>
      let c := fastMass 9 x y z w
      if c = 0 then 0 else (c : Int) * fieldVal k j 9 d X x y z w) 10) 10) m =
    evalCells k j d X (collectY proj9 pack9 x m) := by
  induction m with
  | zero => rfl
  | succ y ih =>
    rw [FastRows.total.eq_2, collectY.eq_2, evalCells_append, ih, evalCells_collectZ]

private theorem evalCells_collectX (k j d X m : Nat) :
    total (fun x => total (fun y => total (fun z => total (fun w =>
      let c := fastMass 9 x y z w
      if c = 0 then 0 else (c : Int) * fieldVal k j 9 d X x y z w) 10) 10) 10) m =
    evalCells k j d X (collectX proj9 pack9 m) := by
  induction m with
  | zero => rfl
  | succ x ih =>
    rw [FastRows.total.eq_2, collectX.eq_2, evalCells_append, ih, evalCells_collectY]

/-- Sparse nonzero cells of `b = 9` across `{0..9}^4`, computed once via `eval%`. -/
def cells9 : List Cell9 := eval% (collectX proj9 pack9 10)

theorem cells9_eq : collectX proj9 pack9 10 = cells9 := by decide +kernel

def evalCellNoD (k j X : Nat) (cell : Cell9) : Int :=
  (cell.c : Int) * (((cell.a1 + cell.a2 * X) ^ k * (cell.a3 + cell.a4 * X) ^ j : Nat) : Int)

def evalCellsNoD (k j X : Nat) : List Cell9 → Int
  | [] => 0
  | cell :: rest => evalCellNoD k j X cell + evalCellsNoD k j X rest

private theorem evalCells_eq_filter (k j d X : Nat) (xs : List Cell9) :
    evalCells k j d X xs = evalCellsNoD k j X (xs.filter fun c => decide (c.d = d)) := by
  induction xs with
  | nil => rfl
  | cons cell rest ih =>
    simp only [evalCells, evalCell, List.filter_cons]
    by_cases h : cell.d = d
    · simp [h, evalCellsNoD, evalCellNoD, ih]
    · simp [h, ih]

def cells9_0 : List Cell9 := eval% (cells9.filter fun c => decide (c.d = 0))
def cells9_1 : List Cell9 := eval% (cells9.filter fun c => decide (c.d = 1))
def cells9_2 : List Cell9 := eval% (cells9.filter fun c => decide (c.d = 2))
def cells9_3 : List Cell9 := eval% (cells9.filter fun c => decide (c.d = 3))
def cells9_4 : List Cell9 := eval% (cells9.filter fun c => decide (c.d = 4))

private theorem cells9_0_eq : (cells9.filter fun c => decide (c.d = 0)) = cells9_0 := by
  decide +kernel
private theorem cells9_1_eq : (cells9.filter fun c => decide (c.d = 1)) = cells9_1 := by
  decide +kernel
private theorem cells9_2_eq : (cells9.filter fun c => decide (c.d = 2)) = cells9_2 := by
  decide +kernel
private theorem cells9_3_eq : (cells9.filter fun c => decide (c.d = 3)) = cells9_3 := by
  decide +kernel
private theorem cells9_4_eq : (cells9.filter fun c => decide (c.d = 4)) = cells9_4 := by
  decide +kernel

def cells9ByDeg (d : Nat) : List Cell9 :=
  match d with
  | 0 => cells9_0
  | 1 => cells9_1
  | 2 => cells9_2
  | 3 => cells9_3
  | 4 => cells9_4
  | _ => cells9.filter fun c => decide (c.d = d)

private theorem cells9ByDeg_eq (d : Nat) :
    (cells9.filter fun c => decide (c.d = d)) = cells9ByDeg d := by
  match d with
  | 0 => exact cells9_0_eq
  | 1 => exact cells9_1_eq
  | 2 => exact cells9_2_eq
  | 3 => exact cells9_3_eq
  | 4 => exact cells9_4_eq
  | _ + 5 => rfl

def fastEvaluate9 (k j d X : Nat) : Int :=
  evalCellsNoD k j X (cells9ByDeg d)

theorem evaluate_eq_fastEvaluate9 (k j d X : Nat) :
    evaluate k j 9 d X = fastEvaluate9 k j d X := by
  unfold evaluate fastEvaluate9
  rw [evalCells_collectX, cells9_eq, evalCells_eq_filter, cells9ByDeg_eq]

#print axioms evaluate_eq_fastEvaluate9
end Alias29.FastEnd
