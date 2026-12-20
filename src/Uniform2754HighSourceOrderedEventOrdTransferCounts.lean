import Uniform2754HighSourceOrderedEventOrdTransferPack
import Uniform2754HighSourceOrderedEventOrdTransferAvoid

/-! Reading a date selects exactly the routes with the prescribed marks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
namespace RequestForest
open ForestJoint ForestMass PinFlow
variable (R : ℕ → Slice) (b : ℕ → ℚ) (P : Finset Pin) (E : ForestMass.Field)

set_option maxRecDepth 20000 in
theorem requests_nn (hb : ∀ s, 0 ≤ b s) (he : ∀ s y, 0 ≤ E s y)
    (t : ℕ) (x : RequestRow) : 0 ≤ requests R b P E t x := by
  have hw : 0 ≤ localWeight b P E t x := by
    refine mul_nonneg (prod_nonneg fun y _ => mul_nonneg (he _ _) ?_)
      (prod_nonneg fun _ _ => pow_nonneg (he _ _) _)
    unfold PinFlow.marked
    have := hb t
    positivity
  let f := branch R P E (labels R b P E 46) t
  have hf (y : Site) : 0 ≤ f y := by
    apply PinFlow.le_def.mpr
    intro A
    dsimp only [f]
    rw [zero_coeff,branch_coeff]
    exact sum_nonneg fun g _ => children_nonneg he (labels_local hb he).nonneg R P t y g
  have hh (y : Site) : 0 ≤ PinFlow.through (t,y) (f y) := by
    apply PinFlow.le_def.mpr
    intro A
    rw [zero_coeff]
    exact ite_nonneg le_rfl (coeff_nonneg (hf y) A)
  unfold requests
  generalize (univ : Finset Site) = s
  exact mul_nonneg (C_nonneg hw) (mul_nonneg (prod_nonneg fun y _ => hf y)
    (prod_nonneg fun y _ => pow_nonneg (hh y) (x.hidden y)))

theorem packed_coeff (t : ℕ) (x : RequestRow) (s : Slice)
    (hs : ∀ y, (t,y) ∈ P ↔ y ∈ s) (U : Finset Pin) (hu : U ⊆ latePins t P) :
    (packed R b P E t x).coeff (marksAt P t ∪ U) =
      if s = x.marks then (requests R b P E t x).coeff U else 0 := by
  have hm : marksAt P t = pinSet t s := by
    ext ⟨a,y⟩
    by_cases h : a = t
    · subst a
      simp [marksAt,pinSet,hs]
    · simp [marksAt,pinSet,h,Ne.symm h]
  have eq : marksAt P t = pinSet t x.marks ↔ s = x.marks := by
    rw [hm]
    constructor
    · intro h
      ext y
      simpa [pinSet] using (show (t,y) ∈ pinSet t s ↔ (t,y) ∈ pinSet t x.marks by rw [h])
    · exact congrArg _
  have hx : ∀ p ∈ pinSet t x.marks, p.1 = t := by
    intro p hp
    obtain ⟨y,_,rfl⟩ := mem_image.mp hp
    rfl
  have ht : ∀ p ∈ marksAt P t, p.1 = t := fun p hp => (mem_filter.mp hp).2
  rw [packed,read_tags t _ _ _ _ hx ht (fun p hp => (mem_filter.mp (hu hp)).2)
    (fun p hp => avoids_requests R b P E t x (ht p hp).le)]
  simp only [eq]

#print axioms packed_coeff
#print axioms requests_nn
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
/-! A comparison of route counts suffices for every future pin set. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
namespace RequestForest
open ForestMass ForestJoint PinFlow

def copies {α : Type} [DecidableEq α] (s : List α) (y : α) : ℕ :=
  (s.filter fun x => decide (x = y)).length

private theorem collect {α : Type} [DecidableEq α] (s : List α) (I : Finset α) (f : α → ℝ)
    (hs : ∀ x ∈ s, x ∉ I → f x = 0) :
    (s.map f).sum = ∑ y ∈ I, (copies s y : ℝ) * f y := by
  induction s with
  | nil => simp [copies]
  | cons a s ih =>
    rw [List.map_cons,List.sum_cons,ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))]
    have eq (y : α) : (copies (a::s) y : ℝ) =
        (if a = y then 1 else 0) + (copies s y : ℝ) := by
      by_cases h : a = y <;> simp [copies,h,add_comm]
    simp only [eq,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul]
    by_cases ha : a ∈ I
    · simp [ha]
    · simp [ha,hs a (by simp) ha]

private theorem list_coeff {α : Type} (s : List α) (g : α → PinFlow Pin) (A : Finset Pin) :
    (s.map g).sum.coeff A = (s.map fun x => (g x).coeff A).sum := by
  induction s with
  | nil => simp [zero_coeff]
  | cons a s ih => simp [add_coeff,ih]

variable (R : ℕ → Slice) (b : ℕ → ℚ) (P : Finset Pin) (E : ForestMass.Field)
  (D : RequestChain RequestRow) (f : ℕ → Slice)

local instance : DecidableEq RequestRow := Classical.typeDecidableEq _

structure RouteBounds (t : ℕ) (x : RequestRow) : Prop where
  support : ∀ y ∈ routes R P t x, f (t+1) = y.marks → y ∈ D.states (t+1)
  edge : ∀ y ∈ D.states (t+1), f (t+1) = y.marks →
    localWeight b P E t x * (copies (routes R P t x) y : ℝ) ≤ D.edge t x y

theorem layer_of_routes (hb : ∀ s, 0 ≤ b s) (he : ∀ s y, 0 ≤ E s y)
    (t : ℕ) (ht : t ≤ 44) (x : RequestRow)
    (hs : ∀ y, (t+1,y) ∈ P ↔ y ∈ f (t+1)) (h : RouteBounds R b P E D f t x) :
    Layer R b P E D f t x := by
  intro U hu
  let I := (D.states (t+1)).filter fun y => f (t+1) = y.marks
  let a := fun y : RequestRow =>
    if f (t+1) = y.marks then (requests R b P E (t+1) y).coeff U else 0
  have hz : ∀ y ∈ routes R P t x, y ∉ I → a y = 0 := by
    intro y hy hn
    exact if_neg fun hm => hn (mem_filter.mpr ⟨h.support y hy hm,hm⟩)
  rw [route_sum R P b E t ht,C_mul_coeff,list_coeff]
  simp only [packed_coeff R b P E (t+1) _ _ hs U hu]
  change localWeight b P E t x * ((routes R P t x).map a).sum ≤ _
  rw [collect _ I a hz,mul_sum]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨hm,hv⟩ := mem_filter.mp hy
  dsimp only [a]
  rw [if_pos hv,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.edge y hm hv)
    (coeff_nonneg (requests_nn R b P E hb he _ _) _)

#print axioms layer_of_routes
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
