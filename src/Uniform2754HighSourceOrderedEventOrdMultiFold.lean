import Uniform2754HighSourceOrderedEventOrdMultiHelper

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

abbrev Payout := List Outcome → ℚ

variable (k : Fin 3) (x : Ticket) (a : ℕ) (p : Phase)

def actualFold : List Helper → Payout → ℚ
  | [], F => F []
  | i :: xs, F => realValue k x a i (fun o => actualFold xs (fun l => F (o :: l)))

def refFold : List Helper → Payout → ℚ
  | [], F => F []
  | i :: xs, F => refValue k a p i (fun o => refFold xs (fun l => F (o :: l)))

def slices (F : Payout) : Prop :=
  ∀ pre post : List Outcome, admissible p (fun o => F (pre ++ (o :: post)))

theorem slices_cons {F : Payout} (h : slices p F) (o : Outcome) :
    slices p (fun l => F (o :: l)) :=
  fun pre post => h (o :: pre) post

theorem fold_mono (xs : List Helper) {F G : Payout} (h : ∀ l, F l ≤ G l) :
    refFold k a p xs F ≤ refFold k a p xs G := by
  induction xs generalizing F G with
  | nil => exact h []
  | cons i xs ih =>
    rw [refFold,refFold]
    apply ref_mono
    exact fun o => ih (fun l => h (o :: l))

theorem fold_nn (d : Fin 4) (xs : List Helper) {F : Payout} (h : ∀ l, 0 ≤ F l) :
    0 ≤ refFold k a (some d) xs F := by
  induction xs generalizing F with
  | nil => exact h []
  | cons i xs ih =>
    rw [refFold]
    apply ref_nn
    exact fun o => ih (fun l => h (o :: l))

theorem fold_slice (xs : List Helper) {F : Payout} (h : slices p F) :
    admissible p (fun o => refFold k a p xs (fun l => F (o :: l))) := by
  cases p with
  | none =>
    simp only [admissible]
    constructor
    · intro m n hmn c
      apply fold_mono
      exact fun l => (show Increasing (fun m c => F ((m,c) :: l)) from h [] l).mask m n hmn c
    intro m
    apply fold_mono
    exact fun l => (show Increasing (fun m c => F ((m,c) :: l)) from h [] l).companion m
  | some d =>
    have good : ∀ l, FrontPay d (fun m c => F ((m,c) :: l)) := fun l => h [] l
    simp only [admissible]
    constructor
    · exact fun m c => fold_nn k a d xs (fun l => (good l).nn m c)
    · exact fun m n hmn c => fold_mono k a (some d) xs (fun l => (good l).mask m n hmn c)
    exact fun m => fold_mono k a (some d) xs (fun l => (good l).companion m)

#print axioms fold_slice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
