import Uniform2754HighSourceOrderedEventOrdGapChoices

/-! The unmarked half-price depends on the occupancy of the neighbor
across the edge. The marked half-price is constant. -/
namespace Uniform2754.GapTransfer
noncomputable section

structure Half where
  vacant : ℝ
  blocked : ℝ
  marked : ℝ
  change : ℝ

namespace Half

variable (h : Half)

def site (a b : Bool) :=
  if a then h.marked else if b then h.blocked else h.vacant

def bond (a b : Bool) := if a = b then (1 : ℝ) else h.change

def boundary (a : Bool) : Pair :=
  if a then (h.blocked*h.change,h.marked) else (h.vacant,h.marked*h.change)

def table : Kernel :=
  ⟨h.vacant^2,h.blocked*h.change*h.marked,h.marked^2⟩

theorem boundary_eq (a b : Bool) :
    atBit (h.boundary a) b = h.bond a b * h.site b a := by
  cases a <;> cases b <;> simp [atBit,boundary,bond,site,mul_comm]

theorem edge_eq (a b : Bool) :
    edge h.table a b = h.site a b * h.bond a b * h.site b a := by
  cases a <;> cases b <;> simp [edge,table,bond,site] <;> ring

def weights (a b c : Bool) := h.site b a * h.site b c

def walk (w : Bool → Bool → Bool → ℝ) (right : Bool) : Bool → List Bool → ℝ
  | a, [] => h.bond a right
  | a, b::xs => h.bond a b * w a b (xs.headD right) * walk w right b xs

theorem tail_eq (r b : Bool) (xs : List Bool) :
    tail h.table (h.boundary r) b xs = h.site b (xs.headD r) * h.walk h.weights r b xs := by
  induction xs generalizing b with
  | nil =>
    rw [tail,walk,boundary_eq]
    cases r <;> cases b <;> simp [bond,mul_comm]
  | cons c xs ih =>
    rw [tail,edge_eq,ih,walk,weights]
    simp only [List.headD_cons]
    ring

theorem charge_eq (l r b : Bool) (xs : List Bool) :
    charge h.table (h.boundary l) (h.boundary r) (b::xs) =
      h.walk h.weights r l (b::xs) := by
  rw [charge,boundary_eq,tail_eq,walk,weights]
  ring

theorem sum_eq (l r : Bool) (n : ℕ) :
    total (n+1) (h.walk h.weights r l) =
      dot (h.boundary l) (h.table.walk n (h.boundary r)) := by
  rw [← charge_sum,total,total]
  simp only [charge_eq]

#print axioms sum_eq
end Half
end
end Uniform2754.GapTransfer
