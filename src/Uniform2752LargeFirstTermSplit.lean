import Uniform2752LargeFirstGuardTransfer

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts Contacts.Masks Witness
variable {q n : ℕ}

def assignmentTest (p : Tapes (Fin q)) (a : Fin q → End) (b : End)
    (A : Finset (ℕ × ℕ)) (f : A → Fin q) (C : Finset (Fin q)) (g : Fin n → Fin q) :=
  realizes p A f ∧ home a b = C ∧ Witness.covers (fun l => supplies (a l) b) C g

def separatedTest (t : Fin q → Path) (a : Fin q → End) (b : End)
    (A : Finset (ℕ × ℕ)) (f : A → Fin q) (C : Finset (Fin q)) (g : Fin n → Fin q) :=
  (∀ u : A, ((t (f u)).site u.val.1).val = u.val.2) ∧ home a b = C ∧
    Witness.covers (fun l => supplies (a l) b) C g

theorem assignment_transfer {p : Tapes (Fin q)} {w : Path}
    {A : Finset (ℕ × ℕ)} {f : A → Fin q} {C : Finset (Fin q)} {g : Fin n → Fin q}
    {a a' : Fin q → End} {b : End}
    (dates : ∀ u ∈ A, datedSite w u)
    (site : ∀ l, (a l).x = p.pos l 44) (target : b.x = w.site 44)
    (t : Fin q → Path)
    (same : ∀ l i, i ≤ Columns.horizon (tested C g l) → (t l).site i = p.pos l i)
    (ends : ∀ l, tested C g l = true → a' l = a l)
    (new : ∀ l, (a' l).x = (t l).site 44)
    (ok : assignmentTest p a b A f C g) :
    separatedTest t a' b A f C g := by
  obtain ⟨hit,rfl,cov⟩ := ok
  obtain ⟨hit',home',cov'⟩ := carry_witness hit dates site target cov t same ends new
  exact ⟨hit',home',by rw [← home']; exact cov'⟩

end Refresh

namespace Refresh
open Contacts Contacts.Masks Witness PhysicalRanks Paths Batch Donor
open _root_.Alias29.Digest (Ticket)
variable {q n : ℕ}

def paths45 (k : Fin 3) (t : Fin q → Tape45 (Event.width k)) :=
  fun l => walk45 (width45 k) (t l)

def columns45 (k : Fin 3) (t : Fin q → Tape45 (Event.width k)) (c : Fin q → Column) :=
  fun l => realize ((paths45 k t l).site 44) (c l)

theorem split_term (k : Fin 3) (r : Ticket)
    (A : Finset (ℕ × ℕ)) (f : A → Fin q) (C : Finset (Fin q)) (g : Fin n → Fin q)
    (dates : ∀ u ∈ A, datedSite (Event.path k r) u)
    (F : Bucket q → ℚ) (G : (Fin q → Tape45 (Event.width k)) → ℚ)
    (nonneg : ∀ t, 0 ≤ G t)
    (bound : ∀ (a : Bucket q) (t : Fin q → Tape45 (Event.width k)), (∀ l, (t l).1 = Event.owner k (a l)) →
      (∀ l i, i ≤ 44 → (paths45 k t l).site i = (Event.path k (a l)).site i) →
      (∀ l i, i < 44 → (paths45 k t l).dir i = (Event.path k (a l)).dir i) →
      F a ≤ G t) :
    avg (fun a => if assignmentTest (Event.tapes k a) (Event.terminal k ∘ a)
        (Event.terminal k r) A f C g then F a else 0) ≤
      avg (fun t => avg (fun c => if separatedTest (paths45 k t) (columns45 k t c)
        (Event.terminal k r) A f C g then G t else 0)) := by
  refine Columns.compare k (tested C g) _ _ ?_
  intro a t c own pos dir ends
  by_cases ok : assignmentTest (Event.tapes k a) (Event.terminal k ∘ a)
      (Event.terminal k r) A f C g
  · have tr : separatedTest (paths45 k t) (columns45 k t c)
        (Event.terminal k r) A f C g :=
      assignment_transfer (p := Event.tapes k a) (a := Event.terminal k ∘ a)
        (w := Event.path k r) (a' := columns45 k t c) (b := Event.terminal k r)
        dates (fun _ => rfl) rfl (paths45 k t) pos ends (fun _ => rfl) ok
    rw [if_pos ok,if_pos tr]
    have lo (l : Fin q) : 44 ≤ Columns.horizon (tested C g l) := by
      unfold Columns.horizon
      split <;> decide
    exact bound a t own (fun l i hi => pos l i (hi.trans (lo l)))
      (fun l i hi => dir l i (lt_of_lt_of_le hi (lo l)))
  rw [if_neg ok]
  split
  · exact nonneg t
  exact le_rfl

end Refresh

namespace Refresh
open Contacts Contacts.Masks Witness

theorem grouped_avg {I X Y Z : Type} [Fintype I] [DecidableEq I]
    [Fintype X] [Fintype Y] [Fintype Z] (ix : X → I) (iy : Y → Z → I)
    (F : X → ℚ) (G : Y → Z → ℚ)
    (le : ∀ i, avg (fun x => if ix x = i then F x else 0) ≤
      avg (fun y => avg (fun z => if iy y z = i then G y z else 0))) :
    avg F ≤ avg (fun y => avg (G y)) := by
  have h := sum_le_sum (s := univ) (fun i _ => le i)
  unfold avg at h ⊢
  rw [← sum_div,sum_comm,← sum_div] at h
  conv_rhs at h =>
    arg 1
    rw [sum_comm]
    arg 2
    ext y
    rw [← sum_div]
  have swap (y : Y) :
      (∑ i, ∑ z, if iy y z = i then G y z else 0) = ∑ z, G y z := by
    rw [sum_comm]
    simp
  simpa only [swap,sum_ite_eq,mem_univ,if_true] using h

theorem strip_home {p : Prop} [Decidable p] {a b : Prop} [Decidable a]
    [Decidable b] (v : ℚ) :
    (if p then if a ∧ b then v else 0 else 0) =
      (if a ∧ p ∧ b then v else 0) := by
  by_cases h : p <;> simp [h]

end Refresh

#print axioms Refresh.assignment_transfer
#print axioms Refresh.split_term
#print axioms Refresh.grouped_avg
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
