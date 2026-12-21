import Uniform2754IncompleteD1IncomingUnits
import Uniform2754IncompleteD1AnchorForward

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

/-- A forward certificate in units of 2⁻²⁵⁶. A source group may have
several states. Its outgoing cap must work separately for each. -/
structure IntegerForward (price : Price) (r : Row) where
  width : 0 < r.width
  groups : ℕ → Finset ℕ
  assign : ℕ → State → ℕ
  states : ℕ → ℕ → List State
  mass : ℕ → ℕ → ℕ
  transfer : ℕ → ℕ → ℕ → ℕ
  pos : ∀ t ≤ r.last, ∀ g ∈ groups t, 0 < mass t g
  start : ∀ k ≤ r.lanes,
    let s : State := ⟨k,k,false,0,0,{}⟩
    assign 0 s ∈ groups 0 ∧ s ∈ states 0 (assign 0 s)
  initial : ∀ g ∈ groups 0, initialUnits r (assign 0) g ≤ mass 0 g
  cover : ∀ t ≤ r.last, ∀ g ∈ groups t, ∀ s ∈ states t g, ∀ d ∈ expand r t s,
    let y := target r t (s.reset r t) d.1 d.2
    assign (t+1) y ∈ groups (t+1) ∧ (d.2.weight ≠ 0 → y ∈ states (t+1) (assign (t+1) y))
  localBound : ∀ t ≤ r.last, ∀ g ∈ groups t, ∀ s ∈ states t g, ∀ h ∈ groups (t+1),
    sent price r t s (mass t g) (assign (t+1)) h ≤ transfer t g h
  incoming : ∀ t ≤ r.last, ∀ h ∈ groups (t+1),
    ∑ g ∈ groups t, transfer t g h ≤ mass (t+1) h

namespace IntegerForward
variable {price : Price} {r : Row} (A : IntegerForward price r)

def forward : AnchorForward ℕ price r where
  groups := A.groups
  assign := A.assign
  states := A.states
  mass := fun t g => (A.mass t g : ℚ) / 2^256
  weight := fun t g h => (A.transfer t g h : ℚ) / A.mass t g
  nn := by intros; positivity
  start := A.start
  initial := by
    intro g hg
    exact (initialUnitsBound A.width _ _).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (A.initial g hg)) (by positivity))
  nonneg := by intros; positivity
  cover := A.cover
  stepBound := by
    intro t ht g hg s hs h hh
    have pos : 0 < (A.mass t g : ℚ) := Nat.cast_pos.mpr (A.pos t ht g hg)
    rw [le_div_iff₀ pos,mul_comm]
    exact (sentBound _ _ _ _ _ _ _).trans (Nat.cast_le.mpr (A.localBound t ht g hg s hs h hh))
  incoming := by
    intro t ht h hh
    refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le.mpr (A.incoming t ht h hh))
      (by positivity : (0:ℚ) ≤ 2^256))
    rw [Nat.cast_sum,Finset.sum_div]
    apply sum_le_sum
    intro g hg
    have pos : 0 < (A.mass t g : ℚ) := Nat.cast_pos.mpr (A.pos t ht g hg)
    rw [div_mul_eq_mul_div,mul_div_cancel₀ _ pos.ne']

def charge (z : ℕ × ℕ) :=
  ∑ g ∈ A.groups (r.last+1),
    if ∃ s ∈ A.states (r.last+1) g, finalClass s = z then A.mass (r.last+1) g else 0

theorem bound (z : ℕ × ℕ) : anchorCost price r z ≤ (A.charge z : ℚ) / 2^256 := by
  refine (A.forward.bound z).trans ?_
  unfold AnchorForward.charge charge
  rw [Nat.cast_sum,Finset.sum_div]
  apply sum_le_sum
  intro g _
  by_cases h : ∃ s ∈ A.states (r.last+1) g, finalClass s = z
  · have h' : ∃ s ∈ A.forward.states (r.last+1) g, finalClass s = z := h
    rw [if_pos h',if_pos h]
    exact le_rfl
  · have h' : ¬ ∃ s ∈ A.forward.states (r.last+1) g, finalClass s = z := h
    rw [if_neg h',if_neg h,Nat.cast_zero,zero_div]

#print axioms bound
end IntegerForward
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
