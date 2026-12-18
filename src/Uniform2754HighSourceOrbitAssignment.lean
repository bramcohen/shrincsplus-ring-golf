import Uniform2754HighSourceOrbitAdmission
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 19000
set_option linter.constructorNameAsVariable false

variable {n : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket)
variable (u : Joint.Query) (C : Programs (firstFrame k y i) k (i+1) u)
    (F : Ticket → Demands u C (n-3))

theorem assignedBudget (early : i<8) (x : Bucket 3) (c : ℕ)
    (nn : ∀ z a d s e g j r,0 ≤ F z a d s e g j r)
    (duty : ∀ a d,a+d≤u.total → ∀ s e,e ∈ Joint.terms → ∀ g j,
      booked (C a d s e).P ((C a d s e).L j) ((C a d s e).A j) g x →
      ∀ r : Bucket (n-3),relax k i y r →
      ∃ v : Allocation k y (n-3) (a+u.extra),∀ b ∈ group k i y (profile k i y r),
      ∃ p : Ticket → Path,Seeded p (Event.path k y) (i+1) ∧
      ∀ z,F z a d s e g j b ≤ (dated u a d * (C a d s e).w j)*admission k y p c v b z) :
    prefixBill k i y u (quote k i y n c) C
      (blend k i y u C (remainderBill (n:=n) k i y u C F)) x := by
  apply mixedBudget _ _ _ _ _ _ _ _ early x c nn
  intro a d h s e m g j live r hr
  obtain ⟨v,w⟩ := duty a d h s e m g j live r hr
  have rate := mul_nonneg (datedNN u a d) ((C a d s e).nn j)
  have q := mul_le_mul_of_nonneg_left (stageBound k i y early (profile k i y r) c v.toStages) rate
  unfold sectionCost at *
  rw [mul_sum,mul_sum] at q
  refine le_trans ?_ q
  apply sum_le_sum
  intro b hb
  obtain ⟨p,seed,price⟩ := w b hb
  have z := avgMono price
  rw [avgMultiple] at z
  exact z.trans (mul_le_mul_of_nonneg_left (admissionBound k i y p seed c v b) rate)

variable (t : Fin 46) (out : Shape → Option Bool)
def forceChoice (G : Ticket → Demands u C n) : Ticket → Demands u C n :=
   fun z a d s e g j b => G (chosen z t (out s)) a d s e g j b

theorem forceBudget (early : i<8) (x : Bucket 3) (G : Ticket → Demands u C n)
    (nn : ∀ z a d s e g j r,0 ≤ G z a d s e g j r)
    (p : ℕ → ℚ) (orig : prefixBill k i y u p C (blend k i y u C G) x) :
    prefixBill k i y u (fun m => 2*p m) C
      (blend k i y u C (forceChoice k i y u C t out G)) x := by
  intro a d h s e m g j l
  have q (r : Bucket n) : 0 ≤ blend k i y u C (forceChoice k i y u C t out G) a d s e g j r :=
    div_nonneg (sum_nonneg fun z _ => nn _ a d s e g j r) (by positivity)
  refine ⟨div_nonneg (sum_nonneg fun z _ => q z) (by positivity),?_⟩
  have r (b : Bucket n) : blend k i y u C (forceChoice k i y u C t out G) a d s e g j b ≤
      2*blend k i y u C G a d s e g j b := by
    unfold blend forceChoice
    cases out s with
    | some d' => exact forceUpper t d' (fun z => G z a d s e g j b) (fun z => nn z a d s e g j b)
    | none =>
      have z : 0 ≤ avg (fun w => G w a d s e g j b) :=
        div_nonneg (sum_nonneg fun w _ => nn w a d s e g j b) (by positivity)
      simp only [chosen]
      linarith only [z]
  have bound := avgMono r
  rw [avgMultiple] at bound
  have z := (orig a d h s e m g j l).2
  rw [markerRate k i early] at z ⊢
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound
    (by positivity : 0≤((1:ℚ)/2048)^3)) (by positivity : 0≤(n.descFactorial 3:ℚ))) ?_
  linarith only [z]
#print axioms assignedBudget
#print axioms forceBudget
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
