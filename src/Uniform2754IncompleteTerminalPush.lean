import Uniform2754IncompleteTerminalOutcomes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
open _root_.Uniform2754.IncompleteWord (Dist push)
variable {X : Type}

theorem Outcomes.against (D : Outcomes X) (F : ℕ → Bool → ℚ≥0) :
    ∑ h ∈ range 16, ∑ s : Bool, D.law h s * F h s =
      ∑ x ∈ D.items, D.weight x * F (D.mask x) (D.stays x) := by
  unfold Outcomes.law
  simp only [sum_mul]
  have swap (h : ℕ) :
      (∑ s : Bool, ∑ x ∈ D.items, (if D.mask x = h ∧ D.stays x = s then D.weight x else 0) * F h s) =
      ∑ x ∈ D.items, ∑ s : Bool, (if D.mask x = h ∧ D.stays x = s then D.weight x else 0) * F h s :=
    sum_comm
  simp_rw [swap]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [sum_eq_single (D.mask x)]
  · simp
  · intro h _ ne
    simp [Ne.symm ne]
  exact fun no => (no (mem_range.mpr (D.small x hx))).elim

def Outcomes.update (D : Outcomes X) (src : Dist) : Dist := fun M I =>
  ∑ x ∈ D.items, ∑ m ∈ range 16,
    if m &&& D.mask x = M ∧ (D.stays x).toNat ≤ I then
      D.weight x * src m (I - (D.stays x).toNat) else 0

theorem Outcomes.pushEq (D : Outcomes X) (src : Dist) :
    push D.law 0 1 src = D.update src := by
  funext M I
  rw [push,Outcomes.update,sum_comm (s:=D.items)]
  apply sum_congr rfl
  intro m _
  let F := fun h (s : Bool) =>
    if m &&& h = M ∧ s.toNat ≤ I then src m (I-s.toNat) else 0
  refine Eq.trans ?_ ((D.against F).trans ?_)
  · apply sum_congr rfl
    intro h _
    apply sum_congr rfl
    intro s _
    simp only [Nat.and_zero,true_and,mul_one,F,mul_ite,mul_zero]
    split_ifs <;> simp [mul_comm]
  simp only [F,mul_ite,mul_zero]

#print axioms Outcomes.pushEq
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
