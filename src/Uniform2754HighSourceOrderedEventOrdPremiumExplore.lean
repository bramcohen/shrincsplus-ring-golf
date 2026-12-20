import Uniform2754HighSourceOrderedEventOrdPremiumObserve
import Uniform2754HighSourceOrderedEventOrdPremiumFront

/-! Disjoint joint-visit recursion with a box-dependent terminal fee.
The fee can price Direct conditions on exactly the tickets used above. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {q : ℕ} (k : Fin 3) (roots : ℕ → Finset Site)
    (fee : (Fin q → Ticket → Prop) → ℚ)

def explore : ℕ → ℕ → Finset Site → (Fin q → Ticket → Prop) → ℚ
  | 0,t,Y,H =>
    ∑ f : Fin q → Site, if ∀ y ∈ Y ∪ roots t, ∃ i, f i = y then
      fee (refineBox H (fun y => (Event.path k y).site t) f) else 0
  | n+1,t,Y,H =>
    let Z := Y ∪ roots t
    ∑ f : Fin q → Option Site, explore n (t+1)
      (outstanding Z (fun i => reported Z (f i))) (refineBox H (observe k t Z) f)

theorem explore_value (P : Bucket q → Prop) (V : Bucket q → ℚ)
    (hfee : ∀ H, boxValue H P V = fee H) (n t : ℕ) (ht : t+n=46)
    (Y : Finset Site) (H : Fin q → Ticket → Prop) :
    boxValue H (fun b => P b ∧ required k roots t Y b) V =
      explore k roots fee n t Y H := by
  induction n generalizing t Y H with
  | zero =>
    obtain rfl : t = 46 := by omega
    let read := fun y => (Event.path k y).site 46
    let ok := fun f : Fin q → Site => ∀ y ∈ Y ∪ roots 46, ∃ i, f i = y
    simp only [required_last]
    rw [refine_value H read (fun f b => P b ∧ ok f) V, explore]
    apply sum_congr rfl
    intro f _
    by_cases h : ok f
    · rw [if_pos h,← hfee]
      simp only [h,and_true]
      rfl
    · rw [if_neg h]
      simp [boxValue,h,Masks.ind,avg]
  | succ n ih =>
    let Z := Y ∪ roots t
    let Q := fun (f : Fin q → Option Site) (b : Bucket q) =>
      P b ∧ required k roots (t+1) (outstanding Z (fun i => reported Z (f i))) b
    have he : (fun b : Bucket q => P b ∧ required k roots t Y b) =
        fun b => Q (fun i => observe k t Z (b i)) b := by
      funext b
      simp only [Q,reported_observe,Z,required_next k roots t (by omega) Y b]
    rw [he,refine_value H (observe k t Z) Q V,explore]
    apply sum_congr rfl
    intro f _
    exact ih (t+1) (by omega) _ _

#print axioms explore_value
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
