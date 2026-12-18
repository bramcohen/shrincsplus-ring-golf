import Uniform2754CallsRegions

/-! Whole indexed first-stage search from the physical table and unused
completion cells. The root offer is indexed by its unmerged pair. -/
namespace Uniform2754.Calls.Wire
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Ans Node)
open Finset BigOperators
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 3000
set_option exponentiation.threshold 600

abbrev RowsSpec := List (ℕ × ℕ)

def levels : Width → RowsSpec
  | .w16 => [(9,9667),(9,2319),(8,1183)]
  | .w32 => [(9,9667),(9,2319),(4,1183),(8,162)]
  | .w64 => [(9,9667),(9,2319),(4,1183),(4,162),(8,77)]

def tree (w : Width) : RowsSpec → Shp
  | [] => privateShape w
  | (b,n)::xs => .join b n (tree w xs) (tree w xs)

def whole (w : Width) : Shp := .join 7 722181 (tree w (levels w)) (tree w (levels w))

theorem whole_eq (w : Width) : whole w = shape w := by cases w <;> rfl

theorem sizes (w : Width) : (levels w).length ≤ 5 ∧
    2^(levels w).length * 2 = w.owners := by cases w <;> decide

variable {p : Place} {s : Shp} {t i : ℕ} {D : Cell → Prop}

def branch (b n : ℕ)
    (l : Reader Cell Ans (Indexed s) (below p t (2*i)))
    (r : Reader Cell Ans (Indexed s) (below p t (2*i+1)))
    (a : Reader Cell Ans Answers D)
    (sep : ∀ k, kids p t i k → D k → False) :
    Reader Cell Ans (Indexed (.join b n s s)) (fun k => kids p t i k ∨ D k) := by
  let z := l.together r (by
    intro k h g
    have := (below_unique h g).2
    omega)
  let c := z.together a sep
  exact Reader.enumeration c

theorem branch_eq (b n : ℕ)
    (l : Reader Cell Ans (Indexed s) (below p t (2*i)))
    (r : Reader Cell Ans (Indexed s) (below p t (2*i+1)))
    (a : Reader Cell Ans Answers D)
    (sep : ∀ k, kids p t i k → D k → False) (h : Draw) :
    (branch b n l r a sep).get h = ((l.get h,r.get h),a.get h) := rfl

abbrev Bases := Fin 64 → Base × Base

variable (w : Width) (pos : Place) (x : Bases)

def climb : ∀ (xs : RowsSpec) (j : ℕ), xs.length ≤ 5 → (j+1)*2^xs.length ≤ 64 →
    Reader Cell Ans (Indexed (tree w xs)) (below pos xs.length j)
  | [],j,_,hj =>
    let o : Fin 64 := ⟨j,by simpa using hj⟩
    (leaf pos w o (x o).1 (x o).2).expand (fun _ a => (At.base a).inside)
  | (b,n)::xs,j,ht,hj => by
    simp only [List.length_cons,Nat.pow_succ] at ht hj
    let k : Fin 5 := ⟨xs.length,ht⟩
    let u : Fin 32 := ⟨j,by
      have z : 1 ≤ 2^xs.length := Nat.one_le_two_pow
      have y := Nat.mul_le_mul_left (j+1) (Nat.mul_le_mul_right 2 z)
      omega⟩
    have cap : (2*j+1+1)*2^xs.length ≤ 64 := by
      rw [show 2*j+1+1 = 2*(j+1) by omega,Nat.mul_assoc,Nat.mul_comm 2,Nat.mul_assoc]
      exact hj
    let l := climb xs (2*j) (by omega)
      ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans cap)
    let r := climb xs (2*j+1) (by omega) cap
    let a := channel pos (.merge k u)
    exact (branch b n l r a (fun _ h g => kids_sep h (At.join g))).expand
      (fun _ h => h.elim kids_parent (fun g => (At.join g).inside))

def searchAt (k : Cell) := kids pos (levels w).length 0 k ∨ upperAt pos .offer k

def sampleAll : Reader Cell Ans (Indexed (whole w)) (searchAt w pos) := by
  have cap : (1+1)*2^(levels w).length ≤ 64 := by
    rw [Nat.mul_comm,(sizes w).2]
    exact width_le w
  let l := climb w pos x (levels w) 0 (sizes w).1
    ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans cap)
  let r := climb w pos x (levels w) 1 (sizes w).1 cap
  exact branch (i:=0) 7 722181 l r (channel pos .offer)
    (fun _ h g => below_offer (kids_parent h) g)

def retarget {s u : Shp} (e : s = u) (a : Reader Cell Ans (Indexed s) D) :
    Reader Cell Ans (Indexed u) D := by subst u; exact a

def searchReader : Reader Cell Ans (Tape Node Ans w) (searchAt w pos) :=
  Reader.enumeration (retarget (whole_eq w) (sampleAll w pos x))

theorem search_law (F : Tape Node Ans w → ℝ) :
    (𝔼 h, F ((searchReader w pos x).get h)) = 𝔼 a, F a :=
  (searchReader w pos x).law F

theorem fresh_positions {w v : Width} {p q : Place} (ne : p ≠ q) (k : Cell)
    (a : searchAt w p k) (b : searchAt v q k) : False := by
  rcases a with a|a <;> rcases b with b|b
  · obtain ⟨_,_,x,_⟩ := kids_parent a
    obtain ⟨_,_,y,_⟩ := kids_parent b
    exact ne (x.unique y).1
  · exact below_offer (kids_parent a) b
  · exact below_offer (kids_parent b) a
  · exact ne (upper_distinct a b).1

#print axioms search_law
#print axioms fresh_positions
end
end Uniform2754.Calls.Wire
