import Alias29PinEndAssigned
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paired PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
variable {X H I : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {M : H → ℚ} {w : Path} {u : ℕ} {key : X → Fin u} {g : H → Status}
structure EndPlan (H : Type) where
  run : H → Run
  marks : H → Option Pin
  guard : H
def EndPlan.fits (t : EndPlan H) (g : H → Status) :=
  (∀ j, bandValid (g j) (t.run j) (t.marks j)) ∧ t.marks t.guard=none
def EndPlan.fee (t : EndPlan H) (u : ℕ) (g : H → Status) :=
  guardFee u (g t.guard) (t.run t.guard) *
    ∏ j ∈ univ.erase t.guard, (bandCost u (g j) (t.run j) (t.marks j)*1020)
def EndPlan.box (t : EndPlan H) (p : X → Path) (w : Path) (S : H → Finset X) :=
  windowAssigned p w S t.run t.marks t.guard
theorem sumEnd (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, Paired.History p key w (S j) 9 (M j) (g j))
    (A : Finset I) (t : I → EndPlan H) (ok : ∀ i ∈ A, (t i).fits g)
    (T : Column → Finset (H → X × Column))
    (dom : ∀ b, ∀ x ∈ T b, ∃ i ∈ A, x ∈ (t i).box p w S b) :
    (∑ b, ((T b).card:ℚ)) ≤ (∏ j, M j) * ∑ i ∈ A, (t i).fee u g := by
  have cover (b : Column) : ((T b).card:ℚ) ≤ ∑ i ∈ A, (((t i).box p w S b).card:ℚ) := by
    rw [←Nat.cast_sum]
    apply Nat.cast_le.mpr
    refine le_trans (card_le_card ?_) (card_biUnion_le (s:=A) (t:=fun i => (t i).box p w S b))
    exact fun x hx => mem_biUnion.mpr (dom b x hx)
  refine (sum_le_sum (fun b _ => cover b)).trans ?_
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i hi
  have h := ok i hi
  refine (chargeAssigned hu hw old h.1 h.2).trans ?_
  rw [EndPlan.fee,←mul_prod_erase _ M (mem_univ (t i).guard)]
  simp_rw [mul_assoc,prod_mul_distrib]
  exact le_of_eq (by ring)
#print axioms sumEnd
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
