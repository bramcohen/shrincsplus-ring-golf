import Uniform2752Trees
import HonestQuerySplit

/-! Complete both child streams without consulting either child's final
replies. This argument is uniform in the local pair enumeration, provided
its only inputs are the row modulus and the children's decoded values. -/

namespace Uniform2752.JoinReplay
open Alias29.Contest Uniform2752.Trees
open scoped Classical
noncomputable section
set_option autoImplicit false

abbrev Table (X : Type) := X → BitVec 256
variable {X B V : Type}

structure Runs (B : Type) where
  first : List B
  batch : List B

def Runs.map (r : Runs B) (f : B → V) : Runs V := ⟨r.first.map f,r.batch.map f⟩

def Runs.keep (r : Runs B) (n : ℕ) : Runs B := ⟨r.first.take n,r.batch.take n⟩

def Runs.both (r : Runs B) : List B := r.first ++ r.batch

structure Rules (X B V : Type) where
  tip : Table X → ℕ → ℕ → B
  addr : ℕ → B → X
  decode : ℕ → BitVec 256 → V
  combine : ℕ → Runs V → Runs V → Runs B

namespace Rules
variable (r : Rules X B V)

def read (g : Table X) (j : ℕ) (b : B) := r.decode j (g (r.addr j b))

/-- Output packets before consulting the producer's own answers. -/
def run (g : Table X) (j : ℕ) : Shape → Runs B
  | .leaf n =>
    let A := (List.range n).map (r.tip g j)
    ⟨A,A⟩
  | .join m _ cap a b =>
    let L := (run g (2*j) a).map (r.read g (2*j))
    let R := (run g (2*j+1) b).map (r.read g (2*j+1))
    (r.combine m L R).keep cap

theorem run_length (g : Table X) (j : ℕ) (t : Shape) :
    (r.run g j t).both.length ≤ 2*t.out := by
  cases t with
  | leaf n => simp [run, Runs.both, Shape.out, Nat.two_mul]
  | join m n c a b =>
    simp only [run, Runs.both, Runs.keep, Shape.out, List.length_append, Nat.two_mul]
    exact Nat.add_le_add (List.length_take_le _ _) (List.length_take_le _ _)

theorem run_congr {g h : Table X}
    (tips : ∀ k n, r.tip g k n = r.tip h k n) (j : ℕ) (t : Shape)
    (agree : ∀ k, 2*j ≤ k → ∀ b, g (r.addr k b) = h (r.addr k b)) :
    r.run g j t = r.run h j t := by
  induction t generalizing j with
  | leaf n => simp only [run, show r.tip g j = r.tip h j from funext (tips j)]
  | join m n c a b left right =>
    have rd (k : ℕ) (hk : 2*j ≤ k) : r.read g k = r.read h k := by
      funext x
      unfold read
      rw [agree k hk]
    simp only [run, left (2*j) (fun k hk => agree k (by omega)),
      right (2*j+1) (fun k hk => agree k (by omega)),
      rd (2*j) (by omega), rd (2*j+1) (by omega)]

/-- False is the left producer. Reused packets may occur in both lists. -/
def calls (g : Table X) (j : ℕ) (a b : Shape) : List (Bool × B) :=
  (r.run g (2*j) a).both.map (Prod.mk false) ++
  (r.run g (2*j+1) b).both.map (Prod.mk true)

theorem calls_length (g : Table X) (j : ℕ) (a b : Shape) :
    (r.calls g j a b).length ≤ 2*a.out + 2*b.out := by
  simp only [calls, List.length_append, List.length_map]
  exact Nat.add_le_add (r.run_length ..) (r.run_length ..)

end Rules

variable {I : Type} (q : I ↪ X)

/-- Fill the reserved classes arbitrarily. -/
def extend (v : Outside q) : Table X :=
  fun x => if h : x ∉ Set.range q then v ⟨x,h⟩ else 0

def Same (g h : Table X) : Prop := ∀ x, x ∉ Set.range q → g x = h x

theorem extend_same (g : Table X) : Same q (extend q (fun x => g x.val)) g := by
  intro x hx
  simp [extend,hx]

namespace Rules
variable (r : Rules X B V) (j : ℕ) (a b : Shape) (pool : (Bool × B) ↪ X)

def select (v : Outside pool) := r.calls (extend pool v) j a b

theorem select_bound (v : Outside pool) :
    (r.select j a b pool v).length ≤ 2*a.out + 2*b.out :=
  r.calls_length _ _ _ _

/-- The immediate children have indices 2j and 2j+1. All the final
addresses needed to generate their packets have indices at least 4j. -/
theorem select_eq (g : Table X)
    (tips : ∀ u v, Same pool u v → ∀ k n, r.tip u k n = r.tip v k n)
    (below : ∀ k, 4*j ≤ k → ∀ d, r.addr k d ∉ Set.range pool) :
    r.select j a b pool (fun x => g x.val) = r.calls g j a b := by
  have eq := extend_same pool g
  have runEq (k : ℕ) (hk : 2*j ≤ k) (t : Shape) :
      r.run (extend pool (fun x => g x.val)) k t = r.run g k t :=
    r.run_congr (tips _ _ eq) k t (fun z hz d => eq _ (below z (by omega) d))
  unfold select calls
  rw [runEq (2*j) (by omega), runEq (2*j+1) (by omega)]

#print axioms run_congr
#print axioms select_bound
#print axioms select_eq
end Rules
end
end Uniform2752.JoinReplay
