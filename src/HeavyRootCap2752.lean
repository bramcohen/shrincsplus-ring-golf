import HeavyRootLists2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Codes
variable {C : Type}

variable (s : Scheme X C) (E : X → X → Prop) (b : X → ℚ)
  (e : X → X → ℚ) (R : Finset X) (u : ℚ)

def cap (A : Finset X) := cappedDirect E b e R A * u

theorem cap_nn (hb : ∀ x, 0 ≤ b x) (he : ∀ x y, 0 ≤ e x y)
    (hu : 0 ≤ u) (l : List C) : 0 ≤ value s E (cap E b e R u) l := by
  unfold value
  cases collect s E l with
  | none => exact le_rfl
  | some A =>
    change 0 ≤ cappedDirect E b e R A * u
    refine mul_nonneg ?_ hu
    unfold cappedDirect
    split
    · exact sum_nonneg fun f _ => charge_nonneg hb he _ _
    exact le_rfl

variable {I : Type} (T : Finset I) (P : I → C → Prop) (μ : I → ℚ)
  {L : Type} [Fintype L]

def Recorded (L : Type) [Fintype L] (l : List C) :=
  ∃ A, collect s E l = some A ∧ Disjoint A R ∧
    ∃ (M : Type) (r : RecordProcess M L X E b e R A),
      (∑ i ∈ passing T P l, μ i) ≤ r.total * u

theorem cap_list (hb : ∀ x, 0 ≤ b x) (he : ∀ x y, 0 ≤ e x y)
    (hu : 0 ≤ u) (l : List C)
    (h : (passing T P l).Nonempty → Recorded s E b e R u T P μ L l) :
    (∑ i ∈ passing T P l, μ i) ≤ value s E (cap E b e R u) l := by
  by_cases ht : (passing T P l).Nonempty
  · obtain ⟨A,hA,dis,M,r,le⟩ := h ht
    rw [value,hA]
    change _ ≤ cappedDirect E b e R A * u
    rw [cappedDirect,if_pos dis]
    exact le.trans (mul_le_mul_of_nonneg_right (r.bound hb he) hu)
  rw [not_nonempty_iff_eq_empty.mp ht,sum_empty]
  exact cap_nn s E b e R u hb he hu l
end Codes

#print axioms Codes.cap_nn
#print axioms Codes.cap_list
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
