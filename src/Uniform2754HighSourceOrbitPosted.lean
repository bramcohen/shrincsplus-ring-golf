import Uniform2754HighSourceOrbitMarked
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 18000

variable (k : Fin 3) (i : ℕ) (hi : i<44) (y : Ticket) (P : Test) (Q : Ticket → ℚ)

def billAt (n c m : ℕ) :=
  (n.choose c:ℚ) * ((n-c).descFactorial m:ℚ) *
    (threeTerms n c m (allTests k y i) (yes P) (no P) (fun a => no P a*Q a) -
      threeTerms n c m (allTests k y (i+1)) (yes P) (no P) (fun a => no P a*Q a))

include hi in
theorem invoice (n c m : ℕ) :
    avg (fun b : Bucket n =>
      Masks.ind (First (Event.tapes k b) (Event.path k y) (Event.digits ∘ b) (Event.digits y) i) *
      weightedCount P Q c m b) = billAt k i y P Q n c m := by
  unfold billAt
  rw [mul_sub,←aggregate,←aggregate]
  unfold avg occupiedCost
  simp_rw [firstDiff k y _ i hi,sub_mul]
  rw [sum_sub_distrib,sub_div]

theorem markerRate (early : i<8) : threeRate k i = (1:ℚ)/2048 := by
  unfold threeRate degreeScale
  rw [max_eq_right (by omega : i+1≤11)]
  fin_cases k <;> decide +kernel

def prefixAmount (n c f : ℕ) :=
  (n.descFactorial 3:ℚ) * ((1:ℚ)/2048)^3 * billAt k i y P Q (n-3) c f

include hi in
theorem paidByCount (early : i<8) (n c f : ℕ)
    (F : Bucket (n-3) → Ticket → ℚ) (price : ℚ)
    (localFee : ∀ r,priorFirst (n:=n) k i y r →
       avg (F r) ≤ price * weightedCount P Q c f r) :
    (n.descFactorial 3:ℚ)*(threeRate k i ^ 3 *
      avg (fun r => Masks.ind (priorFirst (n:=n) k i y r)*avg (F r))) ≤
    prefixAmount k i y P Q n c f * price := by
  unfold prefixAmount
  rw [markerRate k i early,←invoice k i hi y P Q (n-3) c f,mul_assoc,mul_assoc, mul_comm _ price,
    ←avgMultiple price]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply avgMono
  intro r
  by_cases z : priorFirst (n:=n) k i y r
  · have d := localFee r z
    unfold priorFirst at z ⊢
    simpa only [Masks.ind,if_pos z,one_mul] using d
  simp only [priorFirst] at z ⊢
  simp [Masks.ind,z]

variable {n : ℕ} (u : Joint.Query) (C : Programs (firstFrame k y i) k (i+1) u)
    (F : Ticket → Demands u C (n-3))

include hi in
theorem posted (early : i<8) (x : Bucket 3) (c : ℕ)
    (nn : ∀ z a d s e g j r,0 ≤ F z a d s e g j r)
    (duty : ∀ a d,a+d≤u.total → ∀ s e,e ∈ Joint.terms → ∀ g j,
      booked (C a d s e).P ((C a d s e).L j) ((C a d s e).A j) g x →
      ∀ r,priorFirst (n:=n) k i y r →
        avg (fun z => F z a d s e g j r) ≤
          (dated u a d * (C a d s e).w j)*weightedCount P Q c (a+u.extra) r) :
    prefixBill k i y u (prefixAmount k i y P Q n c) C
      (blend k i y u C (remainderBill (n:=n) k i y u C F)) x := by
  apply residualBudget
  intro a d h s e m g j live
  dsimp only
  constructor
  · unfold avg
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro r _
    apply mul_nonneg
    · unfold Masks.ind
      split <;> norm_num
    exact div_nonneg (sum_nonneg fun z _ => nn z a d s e g j r) (by positivity)
  rw [mul_assoc (prefixAmount _ _ _ _ _ _ _ _)]
  exact paidByCount k i hi y P Q early n c (a+u.extra)
    (fun r z => F z a d s e g j r) _ (duty a d h s e m g j live)
#print axioms posted
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask
