import Uniform2752InteriorBandGapWalk

/-! The state for a forward traversal of a minimal set. The
lower bounds on the next endpoints include the strict step. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
open Finset
set_option autoImplicit false

structure Cursor where
  left : ℕ
  right : ℕ
  prior : ℕ
  zero : Bool

def start : Cursor := ⟨0,0,0,false⟩

def Cursor.accept (c : Cursor) (x : Arc) : Prop :=
  x ∈ arcs ∧ c.left ≤ lo x ∧ c.right ≤ hi x ∧ c.prior ≤ lo x ∧
    (c.zero = true → x.1 ≠ 0)

def Cursor.next (c : Cursor) (x : Arc) : Cursor :=
  ⟨lo x+1,hi x+1,c.right,c.zero || decide (x.1 = 0)⟩

def Walk (c : Cursor) : List Arc → Prop
  | [] => True
  | x :: xs => c.accept x ∧ Walk (c.next x) xs

private theorem advance {S : Finset Arc} (m : Minimal S) (valid : S ⊆ arcs)
    (unique : SingleZero S) (xs : List Arc) (c : Cursor)
    (sub : ∀ x ∈ xs, x ∈ S)
    (sort : xs.Pairwise fun x y => lo x < lo y ∧ hi x < hi y)
    (next : ∀ x ∈ xs, c.accept x)
    (skip : ∀ y ∈ xs.tail, c.right ≤ lo y) :
    Walk c xs := by
  induction xs generalizing c with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨inc,ord⟩ := List.pairwise_cons.mp sort
    have first := next x (by simp)
    have hx := sub x (by simp)
    have tail (y) (hy : y ∈ xs) := sub y (by simp [hy])
    refine ⟨first,ih _ tail ord ?_ ?_⟩
    · intro y hy
      have e := inc y hy
      refine ⟨valid (tail y hy),e.1,e.2,skip y hy,?_⟩
      intro h eq
      simp only [Cursor.next,Bool.or_eq_true,decide_eq_true_eq] at h
      rcases h with a|a
      · exact (next y (by simp [hy])).2.2.2.2 a eq
      exact e.1.ne (congrArg lo (unique x hx y (tail y hy) a eq))
    · cases xs with
      | nil => simp
      | cons y ys =>
        intro z hz
        exact m.skip hx (tail y (by simp)) (tail z (by simp [show z ∈ ys from hz]))
          (inc y (by simp)).1 ((List.pairwise_cons.mp ord).1 z hz).1

theorem walk {S : Finset Arc} (m : Minimal S) (valid : S ⊆ arcs)
    (unique : SingleZero S) : Walk start (ordered S) :=
  advance m valid unique _ _ (fun _ h => mem_ordered.mp h) m.sorted
    (fun x hx => ⟨valid (mem_ordered.mp hx),by simp [start]⟩) (by simp [start])

#print axioms walk
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
