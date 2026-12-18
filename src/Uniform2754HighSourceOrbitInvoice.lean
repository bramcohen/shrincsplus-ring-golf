import Uniform2754HighSourceOrbitSchedule
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 19000

variable {n : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket) (B : Ticket → ℕ)
variable (u : Joint.Query) (C : Programs (firstFrame k y i) k (i+1) u)
    (F : Ticket → Demands u C (n-3))

theorem scheduledBudget (early : i<8) (x : Bucket 3) (c : ℕ)
    (nn : ∀ z a d s e g j r,0 ≤ F z a d s e g j r)
    (duty : ∀ a d,a+d≤u.total → ∀ s e,e ∈ Joint.terms → ∀ g j,
      booked (C a d s e).P ((C a d s e).L j) ((C a d s e).A j) g x →
      ∀ r : Bucket (n-3),relax k i y r →
      ∃ v : Schedule (n-3) (a+u.extra),
        (∀ T : Finset (Fin (n-3)),T.card=a+u.extra → ∀ l,∀ q ∈ T,
          (Support k i y B (profile k i y r q) (v T l q))) ∧
        sectionCost k i y (profile k i y r) (fun b => avg (fun z => F z a d s e g j b)) ≤
        dated u a d * (C a d s e).w j *
          sectionCost k i y (profile k i y r) (routeCost k y c (a+u.extra) v)) :
    prefixBill k i y u (amount k i y (survivor k y) (charge k i y B) n c) C
      (blend k i y u C (remainderBill (n:=n) k i y u C F)) x := by
  apply groupedBudget _ _ _ _ _ _ _ _ early x c nn
  intro a d h s e he g j bk r hr
  obtain ⟨v,support,price⟩ := duty a d h s e he g j bk r hr
  refine le_trans price ?_
  have p := scheduleBound k i y B (profile k i y r) c (a+u.extra) v
    (fun T sz l q m => support T sz l q m)
  unfold sectionCost at *
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left p (mul_nonneg (datedNN u a d) ((C a d s e).nn j))
#print axioms scheduledBudget
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
