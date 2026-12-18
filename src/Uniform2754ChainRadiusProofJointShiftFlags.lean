import Uniform2754ChainRadiusProofJointShiftMenu
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000


open Bands.Cohorts.ChainRim.Adjusted.Tight

open PhysicalSum.ChainRim.Temperature (Current)


def boolMax : (n : ℕ) → ((Fin n → Bool) → ℕ) → ℕ
  | 0, f => f (fun _ => false)
  | n+1, f => max (boolMax n (fun v => f (Fin.cons false v)))
      (boolMax n (fun v => f (Fin.cons true v)))

theorem boolMax_le {n : ℕ} {f : (Fin n → Bool) → ℕ} {r : ℕ} :
    boolMax n f ≤ r ↔ ∀ x, f x ≤ r := by
  induction n with
  | zero =>
    rw [boolMax]
    constructor
    · intro h x
      rwa [Subsingleton.elim x (fun _ => false)]
    · intro h
      exact h _
  | succ n ih =>
    rw [boolMax,max_le_iff,ih,ih]
    constructor
    · intro h x
      have h1 : Fin.cons (x 0) (fun i : Fin n => x i.succ) = x := by
        funext i
        cases i using Fin.cases <;> simp
      rw [←h1]
      cases x 0
      · exact h.1 _
      exact h.2 _
    · intro h
      exact ⟨fun _ => h _,fun _ => h _⟩

def okFlag (n : ℕ) (d : Fin 4) (w : Window) (E L : ℕ) (f : Flags) : Bool :=
  @decide (billFlag n d w E L f) (by unfold billFlag legalFlag permitted; infer_instance)

theorem flagYes (n : ℕ) (d : Fin 4) (w : Window) (E L : ℕ) (f : Flags) :
    okFlag n d w E L f = true ↔ billFlag n d w E L f := by
  unfold okFlag
  exact @decide_eq_true_iff (billFlag n d w E L f) (by unfold billFlag legalFlag permitted; infer_instance)

def flagsMax (n : ℕ) (d : Fin 4) (w : Window) (E L : ℕ) (f : Flags → ℕ) :=
  boolMax 6 fun a => if okFlag n d w E L a then f a else 0

theorem flagsMaxEq (n : ℕ) (d : Fin 4) (w : Window) (E L : ℕ) (f : Flags → ℕ) :
    flagsMax n d w E L f = ((univ : Finset Flags).filter (billFlag n d w E L)).sup f := by
  apply le_antisymm
  · refine boolMax_le.mpr fun a => ?_
    split
    · next ha => exact le_sup (f:=f) (mem_filter.mpr ⟨mem_univ _,(flagYes ..).mp ha⟩)
    exact Nat.zero_le _
  refine Finset.sup_le fun a ha => ?_
  have h := (flagYes ..).mpr (mem_filter.mp ha).2
  unfold flagsMax
  apply le_trans _ (boolMax_le.mp le_rfl a)
  simp [h]
#print axioms flagsMaxEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
