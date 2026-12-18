import Uniform2754HighSourceOrbitDormant
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3900000
set_option maxRecDepth 18000

variable {n : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket)


def signature (x : Ticket) (t : Fin (i+1)) :=
  if t.val=i then (decide (send k y i x),false,false)
  else PriorMask.signature k i y x t

def relax (b : Bucket n) := passed (allTests k y i) b ∧ ¬directHere k y b i

theorem weaken {a : Bucket (n-3)} (hi : i<44) (p : priorFirst (n:=n) k i y a) :
    relax k i y a := by
  unfold priorFirst First at p
  rw [relax,allEq k y a i hi.le]
  unfold eitherHere directHere
  tauto

theorem invariant {a b : Bucket n}
    (h : ∀ j,signature k i y (a j)=signature k i y (b j)) :
    Masks.ind (relax k i y a)=Masks.ind (relax k i y b) := by
  have same : passed (allTests k y i) a ↔ passed (allTests k y i) b := by
    unfold passed
    refine forall_congr' fun f => forall_congr' fun m => exists_congr fun j => ?_
    obtain ⟨t,l,w⟩ := List.mem_flatMap.mp m
    have p := List.mem_range.mp l
    have q := congrFun (h j) ⟨t,by omega⟩
    simp only [signature,if_neg p.ne,PriorMask.signature,Prod.mk.injEq,decide_eq_decide] at q
    unfold tests at w
    split at w
    · simp only [List.mem_singleton] at w
      exact w.symm ▸ q.1
    simp at w
    rcases w with rfl|rfl
    · exact q.2.1
    exact q.2.2
  have z : directHere k y a i ↔ directHere k y b i := by
    rw [←sendEq,←sendEq]
    apply exists_congr
    intro j
    have q := congrFun (h j) ⟨i,by omega⟩
    simpa [signature] using q
  rw [relax,relax,propext same,propext z]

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

theorem sectionBound (F G : Bucket (n-3) → ℚ)
    (each : ∀ a,relax k i y a →
       sectionCost k i y (profile k i y a) F ≤ sectionCost k i y (profile k i y a) G) :
    avg (fun b => Masks.ind (relax k i y b)*F b) ≤
    avg (fun b => Masks.ind (relax k i y b)*G b) := by
  unfold avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  have d : ∀ a ∈ (univ : Finset (Bucket (n-3))),profile k i y a ∈ univ.image (profile k i y) :=
    fun a m => mem_image_of_mem _ m
  rw [←sum_fiberwise_of_maps_to d,←sum_fiberwise_of_maps_to d]
  apply sum_le_sum
  intro x hx
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  have fix (f : Bucket (n-3) → ℚ) :
      (∑ b ∈ group k i y (profile k i y a),Masks.ind (relax k i y b)*f b)=
        Masks.ind (relax k i y a)*sectionCost k i y (profile k i y a) f := by
    unfold sectionCost
    rw [mul_sum]
    exact sum_congr rfl fun b m => congrArg (· * f b)
      (invariant k i y fun j => congrFun (mem_filter.mp m).2 j)
  change (∑ b ∈ group k i y (profile k i y a),_ ) ≤ (∑ b ∈ group k i y (profile k i y a),_ )
  rw [fix F,fix G]
  by_cases m : relax k i y a
  · simpa [Masks.ind,m] using each a m
  simp [Masks.ind,m]


variable (P : Test) (Q : Ticket → ℚ) (u : Joint.Query)
    (C : Programs (firstFrame k y i) k (i+1) u)
    (F : Ticket → Demands u C (n-3))


def amount (n c m : ℕ) :=
  (n.descFactorial 3:ℚ) * ((1:ℚ)/2048)^3 *
    (((n-3).choose c:ℚ) * ((n-3-c).descFactorial m:ℚ) *
      threeTerms (n-3) c m (allTests k y i)
        (guarded (send k y i) (yes P)) (guarded (send k y i) (no P))
        (guarded (send k y i) (fun a => no P a*Q a)))

theorem invoice (n c m : ℕ) :
    (n.descFactorial 3:ℚ) * ((1:ℚ)/2048)^3 *
    avg (fun b : Bucket (n-3) =>
      Masks.ind (relax k i y b)*weightedCount P Q c m b)=amount k i y P Q n c m := by
  have eq (b : Bucket (n-3)) : Masks.ind (relax k i y b) =
      Masks.ind (passed (allTests k y i) b) -
      Masks.ind (passed (send k y i::allTests k y i) b) := by
    have q : passed (send k y i::allTests k y i) b ↔
        directHere k y b i ∧ passed (allTests k y i) b := by simp [passed,sendEq]
    by_cases h : directHere k y b i <;> simp [Masks.ind,relax,h,q]
  simp_rw [eq,sub_mul]
  have sub (f g : Bucket (n-3) → ℚ) : avg (fun b => f b-g b)=avg f-avg g := by
    unfold avg
    rw [sum_sub_distrib,sub_div]
  erw [sub (occupiedCost P Q c m (allTests k y i))
    (occupiedCost P Q c m (send k y i::allTests k y i))]
  rw [aggregate,aggregate,threeTerms,amount]
  ring

theorem groupedBudget (early : i<8) (x : Bucket 3) (c : ℕ)
    (nn : ∀ z a d s e g j r,0 ≤ F z a d s e g j r)
    (duty : ∀ a d,a+d≤u.total → ∀ s e,e ∈ Joint.terms → ∀ g j,
      booked (C a d s e).P ((C a d s e).L j) ((C a d s e).A j) g x →
      ∀ r : Bucket (n-3),relax k i y r →
        sectionCost k i y (profile k i y r) (fun b => avg (fun z => F z a d s e g j b)) ≤
        sectionCost k i y (profile k i y r) (fun b =>
          (dated u a d * (C a d s e).w j)*weightedCount P Q c (a+u.extra) b)) :
    prefixBill k i y u (amount k i y P Q n c) C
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
  rw [mul_assoc (amount _ _ _ _ _ _ _ _)]
  let W := fun r => (dated u a d * (C a d s e).w j)*weightedCount (n:=n-3) P Q c (a+u.extra) r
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
  rw [←invoice]
  unfold W
  simp_rw [mul_left_comm (Masks.ind _) (dated u a d * (C a d s e).w j),avgMultiple]
  exact le_of_eq (by ring)
#print axioms groupedBudget
#print axioms sectionProduct
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
