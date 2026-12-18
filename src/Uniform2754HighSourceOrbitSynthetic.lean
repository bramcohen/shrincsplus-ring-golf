import Uniform2754HighSourceOrbitCarrierMass
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000

def merged (t c m : ℕ) (R : ℕ → ℕ → ℚ) :=
  (Masks.ind (0<c)*chance t)*R (c-1) m +
  ((1-chance t)*R c m + ((1-chance t)*m*(2/2048))*R c (m-1))

theorem mergeAvg {X : Type} [Fintype X] (t c m : ℕ) (R : X → ℕ → ℕ → ℚ)
    (pre : ℚ) (f : X → ℚ) :
    pre*avg (fun b => f b*merged t c m (R b)) =
    merged t c m (fun a j => pre*avg (fun b => f b*R b a j)) := by
  unfold merged
  simp_rw [mul_add,mul_left_comm (f _) _ (R _ _ _),avgPlus,avgMultiple]
  ring

variable {n : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket) (P : Test) (Q : Ticket → ℚ)

def mixedCount (c m : ℕ) (b : Bucket n) :=
    merged (i+1) c m (fun a j => weightedCount P Q a j b)
def mixedAmount (n c m : ℕ) :=
    merged (i+1) c m (amount k i y P Q n)

theorem mixedInvoice (n c m : ℕ) :
    (n.descFactorial 3:ℚ) * ((1:ℚ)/2048)^3 *
    avg (fun b : Bucket (n-3) =>
      Masks.ind (relax k i y b)*mixedCount i P Q c m b)=mixedAmount k i y P Q n c m := by
  rw [mixedAmount]
  have z := mergeAvg (i+1) c m (fun b : Bucket (n-3) => fun a j => weightedCount P Q a j b)
    ((n.descFactorial 3:ℚ) * ((1:ℚ)/2048)^3) (fun b => Masks.ind (relax k i y b))
  simp_rw [invoice] at z
  exact z

variable (u : Joint.Query) (C : Programs (firstFrame k y i) k (i+1) u)
    (F : Ticket → Demands u C (n-3))

theorem mixedBudget (early : i<8) (x : Bucket 3) (c : ℕ)
    (nn : ∀ z a d s e g j r,0 ≤ F z a d s e g j r)
    (duty : ∀ a d,a+d≤u.total → ∀ s e,e ∈ Joint.terms → ∀ g j,
      booked (C a d s e).P ((C a d s e).L j) ((C a d s e).A j) g x →
      ∀ r : Bucket (n-3),relax k i y r →
        sectionCost k i y (profile k i y r) (fun b => avg (fun z => F z a d s e g j b)) ≤
        sectionCost k i y (profile k i y r) (fun b =>
          (dated u a d * (C a d s e).w j)*mixedCount i P Q c (a+u.extra) b)) :
    prefixBill k i y u (mixedAmount k i y P Q n c) C
      (blend k i y u C (remainderBill (n:=n) k i y u C F)) x := by
  have hi : i<44 := by omega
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
  rw [mul_assoc (mixedAmount _ _ _ _ _ _ _ _)]
  let W := fun r => (dated u a d * (C a d s e).w j)*mixedCount (n:=n-3) i P Q c (a+u.extra) r
  have z := sectionBound (n:=n) k i y (fun b => avg (fun z => F z a d s e g j b))
    W (duty a d h s e m g j live)
  have init : avg (fun b => Masks.ind (priorFirst (n:=n) k i y b)*avg (fun z => F z a d s e g j b)) ≤
      avg (fun b => Masks.ind (relax k i y b)*avg (fun z => F z a d s e g j b)) := by
    apply avgMono
    intro b
    apply mul_le_mul_of_nonneg_right _ (div_nonneg (sum_nonneg fun z _ => nn z a d s e g j b) (by positivity))
    by_cases p : priorFirst (n:=n) k i y b
    · simp [Masks.ind,p,weaken k i y hi p]
    simp only [Masks.ind,if_neg p]
    split <;> norm_num
  rw [markerRate k i early]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (init.trans z) (by positivity :
    0 ≤ ((1:ℚ)/2048)^3)) (by positivity : 0 ≤ (n.descFactorial 3:ℚ))) ?_
  rw [←mixedInvoice]
  unfold W
  simp_rw [mul_left_comm (Masks.ind _) (dated u a d * (C a d s e).w j),avgMultiple]
  exact le_of_eq (by ring)
#print axioms mixedBudget
#print axioms mixedInvoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
