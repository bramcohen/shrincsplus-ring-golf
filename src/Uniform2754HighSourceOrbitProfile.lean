import Uniform2754HighSourceOrbitConditional
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3900000
set_option maxRecDepth 18000

variable {n : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket)

/-- The per-ticket contributions to the prefix clauses. Only i+1 times matter. -/
def signature (x : Ticket) (t : Fin (i+1)) :=
  (decide (send k y t.val x),decide (childHit k y t.val false x),decide (childHit k y t.val true x))

theorem keepTest {x z : Ticket} (a : signature k i y x=signature k i y z)
    (t : ℕ) (le : t ≤ i) (f : Test) (m : f ∈ tests k y t) : f x ↔ f z := by
  have q := congrFun a ⟨t,by omega⟩
  simp only [signature,Prod.mk.injEq,decide_eq_decide] at q
  unfold tests at m
  split at m
  · simp only [List.mem_singleton] at m
    exact m.symm ▸ q.1
  simp at m
  rcases m with rfl|rfl
  · exact q.2.1
  exact q.2.2

theorem keepPass {a b : Bucket n} (h : ∀ j,signature k i y (a j)=signature k i y (b j))
    (t : ℕ) (le : t ≤ i+1) :
    passed (allTests k y t) a ↔ passed (allTests k y t) b := by
  unfold passed
  refine forall_congr' fun f => forall_congr' fun m => exists_congr fun j => ?_
  obtain ⟨u,l,w⟩ := List.mem_flatMap.mp m
  have p := List.mem_range.mp l
  exact keepTest k i y (h j) u (by omega) f w

theorem invariant {a b : Bucket (n-3)} (hi : i<44)
    (h : ∀ j,signature k i y (a j)=signature k i y (b j)) :
    Masks.ind (priorFirst (n:=n) k i y a)=Masks.ind (priorFirst (n:=n) k i y b) := by
  unfold priorFirst
  rw [firstDiff k y a i hi,firstDiff k y b i hi,
    propext (keepPass k i y h i (by omega)),propext (keepPass k i y h (i+1) le_rfl)]

abbrev Key (i : ℕ) := Fin (i+1) → Bool × Bool × Bool
def profile (b : Bucket n) := signature k i y ∘ b
def group (x : Fin n → Key i) := univ.filter fun b : Bucket n => profile k i y b=x
def sectionCost (x : Fin n → Key i) (F : Bucket n → ℚ) :=
  ∑ b ∈ group k i y x,F b

theorem sectionProduct (x : Fin n → Key i) (W : Fin n → Ticket → ℚ) :
    sectionCost k i y x (fun b => ∏ j,W j (b j)) =
      ∏ j,∑ a : Ticket,if signature k i y a=x j then W j a else 0 := by
  unfold sectionCost group
  rw [sum_filter,Fintype.prod_sum]
  apply sum_congr rfl
  intro b _
  by_cases h : profile k i y b=x
  · rw [if_pos h]
    exact prod_congr rfl fun j _ => (if_pos (show signature k i y (b j)=x j from congrFun h j)).symm
  rw [if_neg h]
  obtain ⟨j,ne⟩ := Function.ne_iff.mp h
  symm
  apply prod_eq_zero (mem_univ j)
  exact if_neg ne

theorem sectionBound (hi : i<44) (F G : Bucket (n-3) → ℚ)
    (each : ∀ a,priorFirst (n:=n) k i y a →
       sectionCost k i y (profile k i y a) F ≤ sectionCost k i y (profile k i y a) G) :
    avg (fun b => Masks.ind (priorFirst (n:=n) k i y b)*F b) ≤
    avg (fun b => Masks.ind (priorFirst (n:=n) k i y b)*G b) := by
  unfold avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  have d : ∀ a ∈ (univ : Finset (Bucket (n-3))),profile k i y a ∈ univ.image (profile k i y) :=
    fun a m => mem_image_of_mem _ m
  rw [←sum_fiberwise_of_maps_to d,←sum_fiberwise_of_maps_to d]
  apply sum_le_sum
  intro x hx
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  have fix (f : Bucket (n-3) → ℚ) :
      (∑ b ∈ group k i y (profile k i y a),Masks.ind (priorFirst (n:=n) k i y b)*f b)=
        Masks.ind (priorFirst (n:=n) k i y a)*sectionCost k i y (profile k i y a) f := by
    unfold sectionCost
    rw [mul_sum]
    exact sum_congr rfl fun b m => congrArg (· * f b)
      (invariant k i y hi fun j => congrFun (mem_filter.mp m).2 j)
  change (∑ b ∈ group k i y (profile k i y a),_ ) ≤ (∑ b ∈ group k i y (profile k i y a),_ )
  rw [fix F,fix G]
  by_cases m : priorFirst (n:=n) k i y a
  · simpa [Masks.ind,m] using each a m
  simp [Masks.ind,m]


variable (P : Test) (Q : Ticket → ℚ) (u : Joint.Query)
    (C : Programs (firstFrame k y i) k (i+1) u)
    (F : Ticket → Demands u C (n-3))

theorem groupedBudget (early : i<8) (x : Bucket 3) (c : ℕ)
    (nn : ∀ z a d s e g j r,0 ≤ F z a d s e g j r)
    (duty : ∀ a d,a+d≤u.total → ∀ s e,e ∈ Joint.terms → ∀ g j,
      booked (C a d s e).P ((C a d s e).L j) ((C a d s e).A j) g x →
      ∀ r,priorFirst (n:=n) k i y r →
        sectionCost k i y (profile k i y r) (fun b => avg (fun z => F z a d s e g j b)) ≤
        sectionCost k i y (profile k i y r) (fun b =>
          (dated u a d * (C a d s e).w j)*weightedCount P Q c (a+u.extra) b)) :
    prefixBill k i y u (prefixAmount k i y P Q n c) C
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
  rw [mul_assoc (prefixAmount _ _ _ _ _ _ _ _)]
  let W := fun r => (dated u a d * (C a d s e).w j)*weightedCount (n:=n-3) P Q c (a+u.extra) r
  have z := sectionBound (n:=n) k i y hi (fun b => avg (fun z => F z a d s e g j b))
    W (duty a d h s e m g j live)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z (by rw [markerRate k i early];positivity :
    0 ≤ threeRate k i ^ 3)) (by positivity : 0 ≤ (n.descFactorial 3:ℚ))) ?_
  have endFee := paidByCount k i hi y P Q early n c (a+u.extra) (fun r _ => W r)
    (dated u a d * (C a d s e).w j) (fun r _ => by rw [avgConst])
  simpa only [avgConst] using endFee
#print axioms groupedBudget
#print axioms sectionProduct
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask
