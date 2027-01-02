import Uniform2754OrdinaryHistoryProbePickFirst
import Uniform2754OrdinaryHistoryCallFold
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

structure Chart where
  D : Type
  count : Fintype D
  eq : DecidableEq D
  menu : D → Finset Wide.Ticket

attribute [instance] Chart.count Chart.eq

def vacant : Chart := ⟨Empty,inferInstance,inferInstance,Empty.elim⟩

def prepend (A B : Chart) : Chart :=
  ⟨A.D ⊕ B.D,inferInstance,inferInstance,Sum.elim A.menu B.menu⟩

def role (D : Type) [Fintype D] [DecidableEq D] (C : Finset Wide.Ticket) : Chart :=
  ⟨D,inferInstance,inferInstance,fun _ => C⟩

def actual (S : Finset H) (f : Gain H) (A : Chart) := roleSum A.menu S f

def stages (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move) :
    ℕ → ℕ → ℕ → (Chart → ℚ) → ℚ
  | 0,_,_,g => g vacant
  | n+1,h,k,g =>
    if k=0 then g vacant else
    match rule h k with
    | .stop => g vacant
    | .draw =>
      ∑ v ∈ live J C h,((min v k : ℕ):ℚ)/k *
        stages J C rule n h (k-v) (fun d => g (prepend (role Unit (supportedAt J C v)) d))
    | .split c =>
      if k ≤ c*h then
        ∑ m ∈ range (c+1),
          (let A := role (Fin m) (supportedAt J C h)
           if k ≤ m*h then g A else
           stages J C rule n (belowHeight J C h) (k-m*h) (fun d => g (prepend A d)))
           / m.factorial
      else g vacant

def stageOutput (J : ℕ) (C : Finset Wide.Ticket) : CallFold.Output Chart :=
  ⟨vacant, fun v => prepend (role Unit (supportedAt J C v)),
    fun m h => role (Fin m) (supportedAt J C h),
    fun m h => prepend (role (Fin m) (supportedAt J C h))⟩

theorem stages_eq_callFold (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move)
    (n h k : ℕ) (g : Chart → ℚ) :
    stages J C rule n h k g =
      CallFold.eval (stageOutput J C) (live J C) (belowHeight J C) rule n h k g := by
  induction n generalizing h k g with
  | zero => rfl
  | succ n ih => simp only [stages, CallFold.eval, stageOutput, ih]

#print axioms stages_eq_callFold

theorem linearStages {Y : Type} (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move)
    (n h k : ℕ) (s : Finset Y) (g : Y → Chart → ℚ) :
    stages J C rule n h k (fun d => ∑ i ∈ s,g i d) =
      ∑ i ∈ s,stages J C rule n h k (g i) := by
  simp only [stages_eq_callFold]
  exact CallFold.linear _ _ _ _ _ _ _ _ _

#print axioms linearStages
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
