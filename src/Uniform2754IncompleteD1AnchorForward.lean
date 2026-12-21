import Uniform2754IncompleteD1RootBound
import Uniform2754IncompleteD1ZeroMoves

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

/-- A single forward pass can price every requested final count and age class. -/
structure AnchorForward (β : Type) [DecidableEq β] (price : Price) (r : Row) where
  groups : ℕ → Finset β
  assign : ℕ → State → β
  states : ℕ → β → List State
  mass : ℕ → β → ℚ
  weight : ℕ → β → β → ℚ
  nn : ∀ t ≤ r.last+1, ∀ g ∈ groups t, 0 ≤ mass t g
  start : ∀ k ≤ r.lanes,
    let s : State := ⟨k,k,false,0,0,{}⟩
    assign 0 s ∈ groups 0 ∧ s ∈ states 0 (assign 0 s)
  initial : ∀ g ∈ groups 0, Frame.initialClassWeight r (assign 0) g ≤ mass 0 g
  nonneg : ∀ t ≤ r.last, ∀ g ∈ groups t, ∀ h ∈ groups (t+1), 0 ≤ weight t g h
  cover : ∀ t ≤ r.last, ∀ g ∈ groups t, ∀ s ∈ states t g, ∀ d ∈ expand r t s,
    let y := target r t (s.reset r t) d.1 d.2
    assign (t+1) y ∈ groups (t+1) ∧ (d.2.weight ≠ 0 → y ∈ states (t+1) (assign (t+1) y))
  stepBound : ∀ t ≤ r.last, ∀ g ∈ groups t, ∀ s ∈ states t g, ∀ h ∈ groups (t+1),
    Frame.classWeight price r t s (assign (t+1)) h ≤ weight t g h
  incoming : ∀ t ≤ r.last, ∀ h ∈ groups (t+1),
    ∑ g ∈ groups t, mass t g * weight t g h ≤ mass (t+1) h

namespace AnchorForward
variable {β : Type} [DecidableEq β] {price : Price} {r : Row} (A : AnchorForward β price r)

def valueAt (t : ℕ) (f : State → ℚ) :=
  Frame.coarseValue (A.groups t) (A.mass t) (fun g => Frame.envelope (A.states t g)) f

theorem first (f : State → ℚ) : root r f ≤ A.valueAt 0 f := by
  refine Frame.root_le_coarseValue (A.groups 0) r (A.assign 0) f (A.mass 0)
    (fun g => Frame.envelope (A.states 0 g)) (fun _ _ => Frame.envelope_nn _ _) ?_ A.initial
  intro k hk
  exact ⟨(A.start k hk).1, Frame.le_envelope (A.start k hk).2 f⟩

theorem push (t : ℕ) (ht : t ≤ r.last) (f : State → ℚ) :
    A.valueAt t (step price r t f) ≤ A.valueAt (t+1) f := by
  refine Frame.coarseValue_push (A.groups t) (A.groups (t+1)) (A.mass t) (A.mass (t+1))
    (A.weight t) (fun g => Frame.envelope (A.states t g))
    (fun h => Frame.envelope (A.states (t+1) h)) price r t f
    (A.nn t (by omega)) (fun _ _ => Frame.envelope_nn _ _) ?_ (A.incoming t ht)
  intro g hg
  exact sparseEnvelope _ price r t _ _ (A.assign (t+1)) f _
    (A.nonneg t ht g hg) (A.cover t ht g hg) (A.stepBound t ht g hg)

theorem finish (z : ℕ × ℕ) (u t : ℕ) (balance : t+u = r.last+1) :
    A.valueAt t (unrestricted price r z u) ≤ A.valueAt (r.last+1) (payout z) := by
  induction u generalizing t with
  | zero =>
    rw [Nat.add_zero] at balance
    rw [balance,unrestricted]
  | succ u ih =>
    rw [unrestricted,show r.last-u = t by omega]
    exact (A.push t (by omega) _).trans (ih (t+1) (by omega))

def charge (z : ℕ × ℕ) :=
  ∑ g ∈ A.groups (r.last+1),
    if ∃ s ∈ A.states (r.last+1) g, finalClass s = z then A.mass (r.last+1) g else 0

theorem bound (z : ℕ × ℕ) : anchorCost price r z ≤ A.charge z := by
  refine (A.first _).trans ((A.finish z (r.last+1) 0 (by omega)).trans ?_)
  unfold valueAt Frame.coarseValue charge
  apply sum_le_sum
  intro g hg
  have nn := A.nn (r.last+1) le_rfl g hg
  split
  · conv_rhs => rw [←mul_one (A.mass (r.last+1) g)]
    exact mul_le_mul_of_nonneg_left (Frame.envelope_le _ _ _ zero_le_one
      (fun s _ => by unfold payout; split <;> norm_num)) nn
  · rename_i none
    have le := Frame.envelope_le (A.states (r.last+1) g) (payout z) 0 le_rfl
      (fun s hs => by rw [payout,if_neg (fun e => none ⟨s,hs,e⟩)])
    exact (mul_le_mul_of_nonneg_left le nn).trans (mul_zero _).le

#print axioms push
#print axioms bound
end AnchorForward
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
