import Uniform2754HighSourceOrderedEventOrdMultiIndependent

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

abbrev Helpers (n : ℕ) := Fin n → Ticket

variable (k : Fin 3) (x : Ticket) (a : ℕ) {n : ℕ}

def outcomes (y : Helpers n) := List.ofFn fun i => observed k x a (y i)

theorem iid_vector (v : Fin n → Helper) (F : Payout) :
    iidValue k x a (List.ofFn v) F =
      weight (fun y : Helpers n => ∀ i, (v i).keep (y i))
        (fun y => F (outcomes k x a y)) := by
  induction n generalizing F with
  | zero =>
    rw [List.ofFn_zero,iid_eq,actualFold]
    simp [weight,outcomes,avgConst]
  | succ n ih =>
    rw [List.ofFn_succ,iid_cons]
    simp only [ih]
    unfold realValue weight
    conv_rhs => rw [avg_head (X := Ticket) (n := n)]
    dsimp only
    apply congrArg avg
    funext y
    by_cases h : (v 0).keep y
    · simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,h,true_and,ite_true]
      apply congrArg avg
      funext ys
      unfold outcomes
      rw [list_cons]
      by_cases hy : ∀ i, (v i.succ).keep (ys i) <;> simp only [hy,ite_false,observed]
    simp only [Fin.forall_fin_succ,Fin.cons_zero,h,false_and,ite_false,avgConst]

theorem iid_const (xs : List Helper) (v : ℚ) :
    iidValue k x a xs (fun _ => v) = (xs.map (fun i => probability i.keep)).prod * v := by
  induction xs with
  | nil => simp [iid_eq,actualFold]
  | cons i xs ih =>
    rw [iid_cons]
    simp only [ih,realValue,weight_const,List.map_cons,List.prod_cons,mul_assoc]

#print axioms iid_vector
#print axioms iid_const
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
