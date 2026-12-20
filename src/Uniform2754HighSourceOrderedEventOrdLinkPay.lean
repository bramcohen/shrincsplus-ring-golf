import Uniform2754HighSourceOrderedEventOrdLinkPlan
import Uniform2754HighSourceOrderedEventOrdLinkVector

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

structure Rule where
  phase : Phase
  paid : Res
  fee : Fin 4 → ℚ
  capacity : ℕ

def Rule.plan (R : Rule) (tail : ℕ → ℚ) : Plan :=
  ⟨R.phase,R.paid,R.fee,0,tail,R.capacity⟩

def immediate (R : Rule) (l : List Outcome) :=
  ∏ i, bitPrice R.phase R.fee i (collected R.paid l i)

theorem rule_pay (R : Rule) (tail : ℕ → ℚ) (l : List Outcome) :
    (R.plan tail).pay l = immediate R l * tail (min 16 (companions l)) := by
  have he : (R.plan tail).pay = fullPay R.phase R.paid R.fee tail 0 := by
    simp only [Rule.plan,Plan.pay]
    cases R.phase with
    | none => exact (full_none _ _ _ _).symm
    | some d => exact (full_front _ _ _ _ d).symm
  rw [he,fullPay,Nat.zero_add]
  rfl

theorem companion_count (l : List Outcome) :
    companions l = (l.map Prod.snd).count true := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    rcases o with ⟨m,c⟩
    unfold companions at *
    cases c <;> simp [ih,Nat.add_comm]

theorem immediate_nn (R : Rule) (h : ∀ i, 0 ≤ R.fee i) (l : List Outcome) :
    0 ≤ immediate R l := by
  apply prod_nonneg
  intro i _
  unfold bitPrice
  split_ifs <;> first | exact h i | norm_num

#print axioms rule_pay
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
