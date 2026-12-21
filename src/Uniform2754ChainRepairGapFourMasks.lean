import Mathlib.Tactic.Ring

/-! A half consists of a possible source, a target in the near half,
and a target in the far half. A far target can only use the local source.
Combine these cases before joining the halves. -/
namespace Uniform2754.RingHalf
variable {R : Type} [CommSemiring R]

abbrev Full (R : Type) := Bool → Bool → Bool → R
abbrev Four (R : Type) := Bool → Bool → R

def shrink (a : Full R) : Four R
  | false, n => a false n false + a true n true
  | true, n => a true n false

def choices (f : Bool → R) := f false + f true

def joint (a b : Full R) :=
  choices fun s => choices fun n => choices fun f =>
  choices fun t => choices fun u => choices fun g =>
  if s.toNat = f.toNat + u.toNat ∧ t.toNat = g.toNat + n.toNat
  then a s n f * b t u g else 0

def pair (a b : Four R) :=
  a false false * b false false + a true false * b false true +
  a false true * b true false + a true true * b true true

theorem joint_eq (a b : Full R) : joint a b = pair (shrink a) (shrink b) := by
  simp [joint, choices, pair, shrink, Bool.toNat]
  ring

/-- s, n, f are the additional weights for selecting this tile in each role.
The first tile is the only possible source. -/
def grow (x s n f : R) (a : Full R) : Full R := fun i j k =>
  a i j k * x +
  (if i then a false j k * s else 0) +
  (if j then a i false k * n else 0) +
  (if k then a i j false * f else 0)

def step (x s n f : R) (a : Four R) : Four R := fun i j =>
  a i j * x + (if i then a false j * s else a true j * f) +
  (if j then a i false * n else 0)

theorem shrink_grow (x s n f : R) (a : Full R)
    (fresh : s = 0 ∨ ∀ i j, a i j true = 0) :
    shrink (grow x s n f a) = step x s n f (shrink a) := by
  funext i j
  rcases fresh with h | h <;> cases i <;> cases j <;>
    simp [shrink, grow, step, h] <;> ring

theorem shrink_add (a b : Full R) :
    shrink (fun i j k => a i j k + b i j k) = fun i j => shrink a i j + shrink b i j := by
  funext i j
  cases i <;> simp [shrink]
  ring

#print axioms joint_eq
#print axioms shrink_grow
#print axioms shrink_add
end Uniform2754.RingHalf
