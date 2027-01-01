import Uniform2752InteriorBandCore

/-! JointTailStep2752. -/
namespace Uniform2752InteriorBandCore.Exact
set_option autoImplicit false
set_option exponentiation.threshold 512
open Uniform2752InteriorBandMatrix
theorem stepZero (v : List Nat) (x y : Nat) :
    (step v x y).getD 0 0 = v.getD 0 0 * x := by
  cases v <;> simp [step,List.getD]

private theorem zipped (v : List Nat) (x y i : Nat) :
    ((v.zip (v.tail ++ [0])).map (fun p => p.2 * x + p.1 * y)).getD i 0 =
      v.getD (i+1) 0 * x + v.getD i 0 * y := by
  induction v generalizing i with
  | nil => simp [List.getD]
  | cons a t ih =>
    cases t with
    | nil => cases i <;> simp [List.getD]
    | cons b t =>
      cases i with
      | zero => rfl
      | succ i => exact ih i

theorem stepAt (v : List Nat) (x y i : Nat) :
    (step v x y).getD (i+1) 0 = v.getD (i+1) 0 * x + v.getD i 0 * y := by
  cases v with
  | nil => simp [step,List.getD]
  | cons a t => exact zipped (a::t) x y i

def repeated (x y : Nat) : Nat → List Nat → List Nat
  | 0, v => v
  | n+1, v => step (repeated x y n v) x y

theorem loopRows {α : Type} (x y : Nat) (row : Nat → List Nat → List α)
    (n : Nat) (z : List α) (v : List Nat) :
    (List.range n).foldl (fun a i => (a.1 ++ row i a.2,step a.2 x y)) (z,v) =
      (z ++ (List.range n).flatMap (fun i => row i (repeated x y i v)), repeated x y n v) := by
  induction n with
  | zero => simp [repeated]
  | succ n ih => simp [List.range_succ,List.foldl_append,ih,repeated]
#print axioms stepAt
#print axioms stepZero
#print axioms loopRows
def flatTail (K : Consts) (T : TailIn) : List TailRow :=
  let forced := if T.force ≠ 0 then 1 else 0
  let zz := (List.range 4).foldl (fun s i => if T.support.testBit i then s + 2 * 2 ^ i else s) 0
  let xx := 16 * (List.range 4).countP (fun i => T.support.testBit i) - zz
  let p0 := if T.force ≠ 0 then step [1] (16 - 2 * 2 ^ (T.force - 1)) (2 * 2 ^ (T.force - 1))
    else [1]
  let ms := if T.support ≠ 0 then 15 - forced else 1
  (List.range (min (T.before + 1) 29)).flatMap fun c =>
    (List.range ms).flatMap fun m =>
      tailCell K T forced c m (repeated xx zz m (repeated 15 1 c p0))

theorem tailRows (K : Consts) (T : TailIn) : tail K T = flatTail K T := by
  unfold tail flatTail
  dsimp only
  rw [loopRows 15 1 (fun c v =>
    ((List.range (if T.support ≠ 0 then 15 - (if T.force ≠ 0 then 1 else 0) else 1)).foldl
        (fun (a : List TailRow × List Nat) m =>
          (a.1 ++ tailCell K T (if T.force ≠ 0 then 1 else 0) c m a.2, step a.2
          (16 * (List.range 4).countP (fun i => T.support.testBit i) -
            (List.range 4).foldl (fun s i => if T.support.testBit i then s + 2 * 2 ^ i else s) 0)
          ((List.range 4).foldl (fun s i => if T.support.testBit i then s + 2 * 2 ^ i else s) 0)))
        ([],v)).1)]
  simp only [List.nil_append]
  apply congrArg (List.flatMap · _)
  funext c
  rw [loopRows _ _ (tailCell K T _ c)]
  rfl
#print axioms tailRows
end Uniform2752InteriorBandCore.Exact
