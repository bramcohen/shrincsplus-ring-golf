import Uniform2754HighSourceOrbitCarrierMass
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000

section
set_option maxHeartbeats 3600000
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
end

variable {n m : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket)

def siteEligible (v : Slot) := 8≤v.t ∧ v.t≤44 ∧ target k y v
structure Permit (n m : ℕ) where
  plan : Schedule n m
  valid : ∀ T : Finset (Fin n),T.card=m → ∀ l,∀ j ∈ T,siteEligible k y (plan T l j)

theorem permitBound (early : i<8) (x : Fin n → Key i) (c : ℕ) (v : Permit k y n m) :
    sectionCost k i y x (routeCost k y c m v.plan) ≤
    sectionCost k i y x (weightedCount (survivor k y) (charge k i y (units k y)) c m) := by
  apply scheduleBound
  intro T h l j u
  obtain ⟨lo,hi,good⟩ := v.valid T h l j u
  exact targetSupport k i y (x j) _ early lo hi good

def quote (n c m : ℕ) := mixedAmount k i y (survivor k y) (charge k i y (units k y)) n c m
def bookedCount (c m : ℕ) (b : Bucket n) :=
    mixedCount i (survivor k y) (charge k i y (units k y)) c m b
structure Stages (n m : ℕ) where
  same : Permit k y n m
  absent : Permit k y n m
  used : Fin m → Permit k y n (m-1)

def stageCost (c : ℕ) (v : Stages k y n m) (b : Bucket n) :=
    (Masks.ind (0<c)*chance (i+1))*routeCost k y (c-1) m v.same.plan b +
    ((1-chance (i+1))*routeCost k y c m v.absent.plan b +
    ((1-chance (i+1))*(2/2048))*∑ j,routeCost k y c (m-1) (v.used j).plan b)

theorem otherNN (t : ℕ) : 0 ≤ 1-chance t := by
  rw [sub_nonneg,chance,div_le_iff₀ (by positivity),one_mul]
  exact one_le_pow₀ (by norm_num)

theorem stageBound (early : i<8) (x : Fin n → Key i) (c : ℕ) (v : Stages k y n m) :
    sectionCost k i y x (stageCost k i y c v) ≤
    sectionCost k i y x (bookedCount k i y c m) := by
  have a := permitBound k i y early x (c-1) v.same
  have b := permitBound k i y early x c v.absent
  have d := sum_le_sum (s:=univ) (fun j _ => permitBound k i y early x c (v.used j))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at d
  have e : 0≤Masks.ind (0<c)*chance (i+1) := by
    unfold Masks.ind chance
    split <;> positivity
  have r := otherNN (i+1)
  have p := add_le_add (mul_le_mul_of_nonneg_left a e)
    (add_le_add (mul_le_mul_of_nonneg_left b r)
      (mul_le_mul_of_nonneg_left d (mul_nonneg r (by norm_num : (0:ℚ)≤2/2048))))
  unfold sectionCost at *
  unfold stageCost bookedCount mixedCount merged
  simp only [sum_add_distrib,←mul_sum]
  rw [sum_comm (s:=group k i y x)]
  exact p.trans (le_of_eq (by ring))
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
