import Uniform2752LargeFirstRecordedSum
import Uniform2752LargeFirstTrialTotal

/-! From counts on the finite physical record sets to the two
concrete account budgets. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Batch Donor UnionLaw Refresh Contacts.Sieve.Large
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {q h : ℕ} (p : Tariff) (P : Plan q) (k : Fin 3) (j : ℕ) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (δ : Fin h → Shift)
    (D : Finset (List Arc)) (r : Ticket)

def trialBudget {L : Type} [Fintype L] (c : Change) (front : ℚ)
    (labels : L → Fin 11 → Option (Fin q)) (live : Draws k q → L → Prop)
    (keep : L → (xs : List Arc) → Fin xs.length → Fin q → Prop) (d : ℕ) (β : ℚ) : Prop :=
  ∀ y, let M := p.historyMask k t (Event.path k r) c y
    p.shiftCost k q j t h (Event.path k r) c y = p.appliedCost k q j t h c M →
    trialBill P k j t S K T δ D r M (p.nameSet k q t r c labels y) live keep d β ≤
      front * ((∏ z, p.readPrice k j t c z (M z)) * p.shiftFactor k q t h) /
        p.totalPower k t r c y

theorem normal_allowance (bound : p.trialBudget P k j t S K T δ D r .normal
    p.initial.zero (fun (_ : Unit) _ => none) (fun _ _ => True)
    (fun _ _ _ _ => True) 0 1) :
    p.allowance k q j t h r .normal p.initial.zero
      (zeroWeights P k j t S K T δ D r) (fun _ _ => none) := by
  apply allowance_of_names
  intro y M hy
  exact le_trans (zero_total P k j t S K T δ D r M
    (p.nameSet k q t r .normal (fun (_ : Unit) _ => none) y)).le (bound y hy)

theorem exit_allowance (en : ∀ xs ∈ D, Enumerated xs) (a : Fin 6) (e : Bool) (c : Change)
    (bound : p.trialBudget P k j t S K T δ D r c (p.initial.mass a / 2)
      (fun l => BoundaryFrame.assign l c) (exitTest k j r a e)
      (nearTest a) (a.val+1) (shareRate k j r a)) :
    p.allowance k q j t h r c (p.initial.mass a / 2)
      (nearWeights P k j t S K T δ D r a e) (fun l => BoundaryFrame.assign l c) := by
  apply allowance_of_names
  intro y M hy
  exact le_trans (near_total P k j t S K T δ D r M
    (p.nameSet k q t r c (fun l => BoundaryFrame.assign l c) y) a e en).le (bound y hy)

#print axioms normal_allowance
#print axioms exit_allowance
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
