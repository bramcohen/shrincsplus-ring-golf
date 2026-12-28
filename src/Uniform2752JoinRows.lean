import Uniform2752JoinHeap

/-! Enumerate the consumers in heap preorder with their actual child
shapes. The root has its own slot limit. The rest use the smaller limit. -/

namespace Uniform2752.JoinRows
open Uniform2752.Trees Uniform2752.JoinHeap
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

def topShape : ℕ → ℕ → Shape
  | 0,_ => .leaf 5
  | f+1,j =>
    if j < 412 then
      let r := Top.row j
      .join r.modulus r.child r.target (topShape f (2*j)) (topShape f (2*j+1))
    else .leaf 5

def layout : Fin 4 → Shape
  | 0 => ht 0
  | 1 => ht 1
  | 2 => ht 2
  | 3 => topShape 9 1

structure Row where
  j : ℕ
  left : Shape
  right : Shape

def rows (j : ℕ) : Shape → List Row
  | .leaf _ => []
  | .join _ _ _ a b => ⟨j,a,b⟩ :: (rows (2*j) a ++ rows (2*j+1) b)

def root (t : Fin 4) : Row :=
  match layout t with
  | .join _ _ _ a b => ⟨1,a,b⟩
  | .leaf n => ⟨1,.leaf n,.leaf n⟩

def rest (t : Fin 4) : List Row :=
  rows 2 (root t).left ++ rows 3 (root t).right

theorem enumerate (t : Fin 4) : rows 1 (layout t) = root t :: rest t := by
  revert t
  exact fun t => by
    match t with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl

def Row.Fits (t : Fin 4) (n : ℕ) (r : Row) : Prop :=
  (1 ≤ r.j ∧ r.j < leaves t) ∧ 2*r.left.out + 2*r.right.out ≤ n

instance (t : Fin 4) (n : ℕ) (r : Row) : Decidable (r.Fits t n) := by
  unfold Row.Fits
  infer_instance

theorem root_ok : ∀ t, (root t).Fits t 43952 := by decide +kernel

theorem rest_ok : ∀ t, (rest t).all (fun r => decide (r.Fits t 10988)) = true ∧
    (rest t).length ≤ 990 := by decide +kernel

theorem site_ok (t : Fin 4) (r : Row) (h : r ∈ rest t) : r.Fits t 10988 :=
  of_decide_eq_true ((List.all_eq_true.mp (rest_ok t).1) r h)

#print axioms enumerate
#print axioms root_ok
#print axioms rest_ok
end Uniform2752.JoinRows
