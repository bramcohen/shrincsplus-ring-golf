import Uniform2752LargeFirstTermSplit

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts Contacts.Masks Witness PhysicalRanks Paths Batch Donor
open _root_.Alias29.Digest (Ticket)
variable {q n : ℕ}

theorem home_filter (i j : Finset (Fin q))
    (a : Prop) [Decidable a] (d : Fin q → Fin 4 → Prop) (g : Fin n → Fin q) (v : ℚ) :
    (if i = j then if a ∧ Witness.covers d i g then v else 0 else 0) =
      (if a ∧ i = j ∧ Witness.covers d j g then v else 0) := by
  by_cases h : i = j <;> simp [h]

theorem split_witness (k : Fin 3) (r : Ticket)
    (A : Finset (ℕ × ℕ)) (f : A → Fin q) (g : Fin n → Fin q)
    (dates : ∀ u ∈ A, datedSite (Event.path k r) u)
    (F : Bucket q → ℚ) (G : (Fin q → Tape45 (Event.width k)) → ℚ)
    (nonneg : ∀ t, 0 ≤ G t)
    (bound : ∀ (a : Bucket q) (t : Fin q → Tape45 (Event.width k)), (∀ l, (t l).1 = Event.owner k (a l)) →
      (∀ l i, i ≤ 44 → (paths45 k t l).site i = (Event.path k (a l)).site i) →
      (∀ l i, i < 44 → (paths45 k t l).dir i = (Event.path k (a l)).dir i) →
      F a ≤ G t) :
    avg (fun a => if realizes (Event.tapes k a) A f ∧
        Witness.covers (fun l => supplies (Event.terminal k (a l)) (Event.terminal k r))
          (home (Event.terminal k ∘ a) (Event.terminal k r)) g then F a else 0) ≤
      avg (fun t => avg (fun c => if
        (∀ u : A, ((paths45 k t (f u)).site u.val.1).val = u.val.2) ∧
        Witness.covers (fun l => supplies (columns45 k t c l) (Event.terminal k r))
          (home (columns45 k t c) (Event.terminal k r)) g then G t else 0)) := by
  refine grouped_avg (fun a : Bucket q => home (Event.terminal k ∘ a) (Event.terminal k r))
    (fun t c => home (columns45 k t c) (Event.terminal k r)) _ _ ?_
  intro C
  simp only [home_filter]
  have h := split_term k r A f C g dates F G nonneg bound
  unfold assignmentTest separatedTest at h
  convert h using 1
  · apply congrArg avg
    funext x
    congr 1
  · apply congrArg avg
    funext y
    apply congrArg avg
    funext z
    congr 1
end Refresh
namespace Refresh
open Contacts Contacts.Masks Witness
variable {q : ℕ}

theorem witness_average {X : Type} [Fintype X] (F : X → ℚ)
    (J : (n : Fin 5) → (Fin n.val → Fin q) → X → ℚ)
    (H : (n : Fin 5) → (Fin n.val → Fin q) → ℚ)
    (expand : ∀ x, F x ≤ ∑ n, (∑ g, J n g x) / (n.val.factorial : ℚ))
    (pay : ∀ n g, avg (J n g) ≤ H n g) :
    avg F ≤ ∑ n, (∑ g, H n g) / (n.val.factorial : ℚ) := by
  unfold avg at *
  refine le_trans (div_le_div_of_nonneg_right
    (sum_le_sum (s := univ) fun x _ => expand x) (by positivity)) ?_
  rw [sum_comm,sum_div]
  refine sum_le_sum fun n _ => ?_
  rw [← sum_div,div_right_comm,sum_comm,sum_div]
  exact div_le_div_of_nonneg_right (sum_le_sum fun g _ => pay n g) (by positivity)

theorem guard_realizes (a : Fin q → End) (b : End) (p : Prop) [Decidable p]
    (x : ℚ) (hx : 0 ≤ x) :
    (if p ∧ Guard a b then x else 0) ≤
      ∑ n : Fin 5, (∑ g : Fin n.val → Fin q, if p ∧
        Witness.covers (fun l => supplies (a l) b) (home a b) g then x else 0) /
        (n.val.factorial : ℚ) := by
  by_cases hp : p
  · simpa only [hp,true_and] using outside_total a b x hx
  simp [hp]

end Refresh
namespace Refresh
open Contacts Contacts.Masks Witness PhysicalRanks Paths Batch Donor
open _root_.Alias29.Digest (Ticket)
variable {q n : ℕ}

theorem split_guard (k : Fin 3) (r : Ticket)
    (A : Finset (ℕ × ℕ)) (f : A → Fin q)
    (dates : ∀ u ∈ A, datedSite (Event.path k r) u)
    (F : Bucket q → ℚ) (G : (Fin q → Tape45 (Event.width k)) → ℚ)
    (hf : ∀ a, 0 ≤ F a)
    (nonneg : ∀ t, 0 ≤ G t)
    (bound : ∀ (a : Bucket q) (t : Fin q → Tape45 (Event.width k)), (∀ l, (t l).1 = Event.owner k (a l)) →
      (∀ l i, i ≤ 44 → (paths45 k t l).site i = (Event.path k (a l)).site i) →
      (∀ l i, i < 44 → (paths45 k t l).dir i = (Event.path k (a l)).dir i) →
      F a ≤ G t) :
    avg (fun a => if realizes (Event.tapes k a) A f ∧
        Guard (Event.terminal k ∘ a) (Event.terminal k r) then F a else 0) ≤
      ∑ n : Fin 5, (∑ g : Fin n.val → Fin q,
        avg (fun t => avg (fun c => if
          (∀ u : A, ((paths45 k t (f u)).site u.val.1).val = u.val.2) ∧
          Witness.covers (fun l => supplies (columns45 k t c l) (Event.terminal k r))
            (home (columns45 k t c) (Event.terminal k r)) g then G t else 0))) /
        (n.val.factorial : ℚ) := by
  refine witness_average (q := q) _ (fun _ g a =>
    if realizes (Event.tapes k a) A f ∧
        Witness.covers (fun l => supplies (Event.terminal k (a l)) (Event.terminal k r))
          (home (Event.terminal k ∘ a) (Event.terminal k r)) g then F a else 0) _ ?_ ?_
  · intro a
    exact guard_realizes _ _ _ _ (hf a)
  intro n g
  exact split_witness k r A f g dates F G nonneg bound
end Refresh
#print axioms Refresh.split_witness
#print axioms Refresh.witness_average
#print axioms Refresh.split_guard
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
