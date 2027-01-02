import Uniform2754TransportBottomDriverPosted
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550

/-- At each step the current public state supplies the request and determines
what else will be released. The next state sees only the accumulated releases.
The state can retain a first-answer cache, prior rows and all earlier replies. -/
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

/-- Compare public runs when only one unreleased coordinate changes. -/
theorem preserved_of_hidden_step (q : PublicRun D S) (x y : D → Label) (j : D)
    (same : ∀ k, k ≠ j → x k = y k) (start : q.initial = p.initial)
    (grants : ∀ m, let s := p.run x m
      p.merge s j = false → q.grant s.1 = p.grant s.1)
    (next : ∀ m, let s := p.run x m
      p.merge s j = false → q.next s.1 (visible x (p.merge s)) = p.next s.1 (visible x (p.merge s)))
    (n : ℕ) (hidden : (p.run x n).2 j = false) : q.run y n = p.run x n := by
  induction n with
  | zero => simp only [run, start]
  | succ n ih =>
    let s := p.run x n
    change p.merge s j = false at hidden
    have prev : s.2 j = false := (Bool.or_eq_false_iff.mp hidden).1
    have mask : q.merge s = p.merge s := by
      unfold merge
      rw [grants n hidden]
    have view : visible y (p.merge s) = visible x (p.merge s) := by
      funext i
      by_cases hi : i = j
      · subst i
        simp [visible,hidden]
      · rw [visible,visible,same i hi]
    rw [run,run,ih prev]
    change q.step y s = p.step x s
    unfold step
    rw [mask, view, next n hidden]

theorem preserved (x y : D → Label) (j : D) (same : ∀ k, k ≠ j → x k = y k)
    (n : ℕ) (hidden : (p.run x n).2 j = false) : p.run y n = p.run x n :=
  p.preserved_of_hidden_step p x y j same rfl (fun _ _ => rfl) (fun _ _ => rfl) n hidden

#print axioms preserved_of_hidden_step
#print axioms preserved

def action (n : ℕ) : Action D where
  view x := ((p.run x n).2,p.request (p.run x n).1)
  respects x j h y same := by
    have eq := p.preserved x y j same n h
    rw [eq]

/-- If the two executions differ after n steps then some earlier public
prefix has already witnessed a different response. -/
theorem first_difference (x : D → Label) (real : ℕ → S × (D → Bool))
    (start : real 0 = p.run x 0) (n : ℕ) (diff : real n ≠ p.run x n) :
    ∃ i : Fin n, real i.val = p.run x i.val ∧ real (i.val+1) ≠ p.step x (real i.val) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases eq : real n = p.run x n
    · exact ⟨⟨n,by omega⟩,eq,by simpa only [eq,run] using diff⟩
    · obtain ⟨i,hi,hd⟩ := ih eq
      exact ⟨i.castSucc,hi,hd⟩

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

def actions (p : Program m S) (n : ℕ) : Posted m n :=
  fun e out E i => (p e out E).action i.val

theorem public_bound (p : Program m S) (n : ℕ) :
    (((successes m pos sk policy fuel).filter
      (Incident m pos sk policy fuel again fs (actions m p n))).card : ℚ) ≤
      (n * Menu.f) * (successes m pos sk policy fuel).card :=
  (incident_bound m pos sk policy fuel again fs (actions m p n)).trans
    (mul_le_mul_of_nonneg_right (Probe.input n) (Nat.cast_nonneg _))

#print axioms public_bound
end Bottom.Active
end
end Uniform2754.Menu.Transport.QueueSite.Layout
