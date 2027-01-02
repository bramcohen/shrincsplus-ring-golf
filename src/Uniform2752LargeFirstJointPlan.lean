import Uniform2752LargeFirstFinalSites

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace UnionLaw
open Contacts PhysicalRanks
variable {I V L : Type} [Fintype V] [Fintype L] [DecidableEq L]

def cappedBill (s : V → L → Site) (x : Site) (F : V → ℚ) :=
  min (avg F) (columnBill s x F)

theorem joint_bill (s : V → L → Site) (x : Site) (D : Finset I)
    (w : I → ℚ) (F : I → V → ℚ) (C : I → ℚ)
    (hw : ∀ i ∈ D, 0 ≤ w i)
    (bound : ∀ i ∈ D, C i ≤ cappedBill s x (F i)) :
    (∑ i ∈ D, w i * C i) ≤ cappedBill s x (fun v => ∑ i ∈ D, w i * F i v) := by
  unfold cappedBill
  rw [avg_distribute,bill_distribute]
  refine le_min (sum_le_sum fun i hi => ?_) (sum_le_sum fun i hi => ?_)
  · exact mul_le_mul_of_nonneg_left ((bound i hi).trans (min_le_left _ _)) (hw i hi)
  exact mul_le_mul_of_nonneg_left ((bound i hi).trans (min_le_right _ _)) (hw i hi)

theorem joint_unit (s : V → L → Site) (x : Site) (D : Finset I)
    (F : I → V → ℚ) (C : I → ℚ) (bound : ∀ i ∈ D, C i ≤ cappedBill s x (F i)) :
    (∑ i ∈ D, C i) ≤ cappedBill s x (fun v => ∑ i ∈ D, F i v) := by
  simpa only [one_mul] using joint_bill s x D (fun _ => 1) F C (fun _ _ => zero_le_one) bound

end UnionLaw
namespace Refresh
open Contacts PhysicalRanks Paths Batch Donor UnionLaw
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def massPlan (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms)
    (v : Fin q → Tape45 (Event.width k)) : ℚ :=
  let D := ordinaryDates j M
  let w := Event.path k r
  ∑ m ∈ plans w D j T, pickCost D K T m *
    ∑ f ∈ legalLabels q (footprint w D m),
      assigned k (footprint w D m) f (prior P k j b t r M S) v

theorem joint_plan (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) :
    meanPlan P k j b t r M S K T ≤
      cappedBill (finalSites k) ((Event.path k r).site 44) (massPlan P k j b t r M S K T) := by
  let D := ordinaryDates j M
  let w := Event.path k r
  let G := prior P k j b t r M S
  let A := fun m : D → Pick => footprint w D m
  unfold meanPlan
  dsimp only
  simp only [← mul_sum]
  refine joint_bill (finalSites k) (w.site 44) (plans w D j T) (pickCost D K T)
    (fun m v => ∑ f ∈ legalLabels q (A m), assigned k (A m) f G v)
    (fun m => ∑ f ∈ legalLabels q (A m), meanQuote k r (A m) f G)
    (fun m _ => prod_nonneg fun _ _ => pricePick_nonneg _ _ _) ?_
  intro m _
  refine joint_unit _ _ (legalLabels q (A m)) (fun f => assigned k (A m) f G)
    (fun f => meanQuote k r (A m) f G) ?_
  intro f _
  unfold meanQuote
  rw [as_columns]
  exact le_rfl

def massAll (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms)
    (v : Fin q → Tape45 (Event.width k)) :=
  ∑ M, massPlan P k j b t r M S K T v

theorem joint_all (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) :
    (∑ M, meanPlan P k j b t r M S K T) ≤
      cappedBill (finalSites k) ((Event.path k r).site 44) (massAll P k j b t r S K T) :=
  joint_unit _ _ univ (fun M => massPlan P k j b t r M S K T)
    _ (fun M _ => joint_plan P k j b t r M S K T)

end Refresh
namespace Refresh
open Contacts PhysicalRanks Paths Batch Donor UnionLaw
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

theorem mass_nonneg (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms)
    (v : Fin q → Tape45 (Event.width k)) :
    0 ≤ massAll P k j b t r S K T v := by
  unfold massAll massPlan
  dsimp only
  refine sum_nonneg fun M _ => sum_nonneg fun m _ => mul_nonneg ?_ (sum_nonneg fun f _ => ?_)
  · exact prod_nonneg fun _ _ => pricePick_nonneg _ _ _
  unfold assigned
  split
  · exact frontWeight_nonneg _ _ _ _ _ _ _ _ _ _
  exact le_rfl

theorem mass_count (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms)
    (v : Fin q → Tape45 (Event.width k)) (paid : massAll P k j b t r S K T v ≠ 0) :
    (atCenter (finalSites k v) ((Event.path k r).site 44)).card =
      (t.state (Fin.last 11)).1.val := by
  by_contra bad
  have no (M : Fin 11 → Miss) : prior P k j b t r M S v = 0 :=
    Classical.byContradiction fun h => bad (final_count P k j b t r M S v h)
  apply paid
  simp only [massAll,massPlan,assigned,no,ite_self,sum_const_zero,mul_zero]

end Refresh
#print axioms UnionLaw.joint_bill
#print axioms Refresh.joint_plan
#print axioms Refresh.joint_all
#print axioms Refresh.mass_nonneg
#print axioms Refresh.mass_count
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
