import Uniform2752LargeFirstFrontWeight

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
variable {q : ℕ}

def plainQuote (k : Fin 3) (A : Finset (ℕ × ℕ)) (f : A → Fin q)
    (G : (Fin q → Tape45 (Event.width k)) → ℚ) : ℚ :=
  avg fun v => if ∀ u : A, ((paths45 k v (f u)).site u.val.1).val = u.val.2 then G v else 0

def cappedQuote (k : Fin 3) (r : Ticket) (A : Finset (ℕ × ℕ)) (f : A → Fin q)
    (G : (Fin q → Tape45 (Event.width k)) → ℚ) : ℚ :=
  min (plainQuote k A f G) (guardQuote k r A f G)

theorem fixed_column {X : Type} [Fintype X] [Nonempty X] (x : ℚ) :
    avg (fun _ : X => x) = x := by
  rw [avg,sum_const,card_univ,nsmul_eq_mul,mul_comm]
  exact mul_div_cancel_right₀ _ (by positivity)

theorem front_capped (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (hj : j < 36)
    (A : Finset (ℕ × ℕ)) (f : A → Fin q) (dates : ∀ u ∈ A, datedSite (Event.path k r) u) :
    avg (fun a => if realizes (Event.tapes k a) A f ∧
        Guard (Event.terminal k ∘ a) (Event.terminal k r) then
        frontWeight P k j b t r M S (Event.owner k ∘ a) (Event.tapes k a) else 0) ≤
      cappedQuote k r A f (fun v =>
        frontWeight P k j b t r M S (fun l => (v l).1) (bundle45 k v)) := by
  refine le_min ?_ (front_split P k j b t r M S hj A f dates)
  let G := fun v : Fin q → Tape45 (Event.width k) =>
    if ∀ u : A, ((paths45 k v (f u)).site u.val.1).val = u.val.2 then
      frontWeight P k j b t r M S (fun l => (v l).1) (bundle45 k v) else 0
  letI : Nonempty Column := ⟨(Columns.unpack k false (r,false)).2.1⟩
  change _ ≤ avg G
  have eq : avg (fun v => avg (fun _ : Fin q → Column => G v)) = avg G :=
    congrArg avg (funext fun v => fixed_column (X := Fin q → Column) (G v))
  refine le_trans ?_ eq.le
  refine Columns.compare k (fun _ => false) _ (fun v _ => G v) ?_
  intro a v _ own pos dir _
  have same := weight_before P k j b t r M S hj a (fun l => (v l).1) (bundle45 k v)
    own (fun l i hi => pos l i (hi.trans (by decide)))
      (fun l i hi => dir l i (lt_of_lt_of_le hi (by decide)))
  unfold G
  split
  · next h =>
    have hit := carry_labels h.1 dates (fun _ => false) (by simp) (paths45 k v) pos
    rw [if_pos hit,same]
  split
  · exact frontWeight_nonneg _ _ _ _ _ _ _ _ _ _
  exact le_rfl

end Refresh
#print axioms Refresh.front_capped
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
