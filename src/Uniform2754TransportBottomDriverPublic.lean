import Uniform2754TransportBottomDriverPosted
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550
structure PublicRun (D S : Type) where
 initial : S
 request : S → ℕ
 grant : S → D → Bool
 next : S → (D → Option Label) → S
namespace PublicRun
variable {D S : Type} (p : PublicRun D S)
def merge (s : S × (D → Bool)) : D → Bool := fun j => s.2 j || p.grant s.1 j
def visible (x : D → Label) (rel : D → Bool) (i : D) :=
 if rel i then some (x i) else none
def step (x : D → Label) (s : S × (D → Bool)) :=
 (p.next s.1 (visible x (p.merge s)),p.merge s)
def run (x : D → Label) : ℕ → S × (D → Bool)
 | 0 => (p.initial,fun _ => false)
 | n+1 => p.step x (run x n)
theorem preserved (x y : D → Label) (j : D) (same : ∀ k, k ≠ j → x k = y k)
  (n : ℕ) (hidden : (p.run x n).2 j = false) : p.run y n = p.run x n := by
 induction n with
 | zero => rfl
 | succ n ih =>
   change p.merge (p.run x n) j = false at hidden
   have prev : (p.run x n).2 j = false := (Bool.or_eq_false_iff.mp hidden).1
   have e : visible y (p.merge (p.run x n)) = visible x (p.merge (p.run x n)) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [visible,hidden]
    · rw [visible,visible,same i hi]
   rw [run,run,ih prev]
   unfold step
   rw [e]
def action (n : ℕ) : Action D where
 view x := ((p.run x n).2,p.request (p.run x n).1)
 respects x j h y same := by
  have eq := p.preserved x y j same n h
  rw [eq]
end PublicRun
namespace Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Search Finset
variable {S : Type} (m : Width) (pos : Place) (sk : Answer)
 (policy : EnvironmentData → Uniform2754.Calls.Request) (fuel : ℕ)
 (again : List (Owner m)) (fs : List (Visit (physicalLayout m pos)))
abbrev Program (S : Type) := Data → Cursor (Owner m) (Book m) →
 (Owner m × Coord → Finset Label) → PublicRun (Owner m × Coord) S
end Bottom.Active
end
end Uniform2754.Menu.Transport.QueueSite.Layout
