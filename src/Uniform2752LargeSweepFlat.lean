import Uniform2752LargeSweepGroup
import Uniform2752LargeSweepMatching

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]
open scoped Classical

/-- Choose monomials newest first. An older site can feed a newer one,
so the continuation receives the union of all chosen sites. -/
def integrate (E : X → X → Prop) : List (Root X) → (Finset X → ℚ) → ℚ
  | [], F => F ∅
  | v :: vs, F => ∑ U : Finset X, v.coeff U * integrate E vs (fun A =>
      if Disjoint A U ∧ outward E U (A ∪ U) then F (A ∪ U) else 0)

@[simp] theorem integrate_zero (E : X → X → Prop) (vs : List (Root X)) :
    integrate E vs (fun _ => 0) = 0 := by
  induction vs <;> simp [integrate, *]

theorem integrate_le_sum {Y : Type} (E : X → X → Prop) (vs : List (Root X))
    (I : Finset Y) (w : Y → ℚ) (F : Finset X → ℚ) (G : Y → Finset X → ℚ)
    (h : ∀ A, F A ≤ ∑ g ∈ I, G g A * w g) :
    integrate E vs F ≤ ∑ g ∈ I, integrate E vs (G g) * w g := by
  induction vs generalizing F G with
  | nil => exact h ∅
  | cons v vs ih =>
    simp only [integrate,sum_mul]
    rw [sum_comm (s := I)]
    refine sum_le_sum fun U _ => ?_
    simp only [mul_assoc,← mul_sum]
    refine mul_le_mul_of_nonneg_left (ih _ (fun g A =>
      if Disjoint A U ∧ outward E U (A ∪ U) then G g (A ∪ U) else 0) ?_) (v.hc U)
    intro A
    by_cases p : Disjoint A U ∧ outward E U (A ∪ U)
    · simpa only [if_pos p] using h (A ∪ U)
    · simp [p]
variable {X : Type} [Fintype X] [DecidableEq X]
open scoped Classical

def cappedDirect (E : X → X → Prop) (b : X → ℚ) (e : X → X → ℚ) (R A : Finset X) :=
  if Disjoint A R then direct E b e A (A ∪ R) else 0

def flat (E : X → X → Prop) (b : X → ℚ) (e : X → X → ℚ)
    (vs : List (Root X)) (R : Finset X) :=
  integrate E vs (cappedDirect E b e R)

theorem flat_nil (E : X → X → Prop) (b : X → ℚ) (e : X → X → ℚ) :
    flat E b e [] = plain b := by
  funext R
  have only : family E ∅ R = {fun _ => none} := by
    ext f
    rw [family,mem_filter,mem_singleton]
    constructor
    · intro h
      funext y
      cases eq : f y with
      | none => rfl
      | some x => exact absurd (h.2.2 y x eq).1 (notMem_empty x)
    · rintro rfl
      simp [admissible,distinct]
  simp [flat,integrate,cappedDirect,direct,only,charge,choice,plain]

theorem capped_split (E : X → X → Prop) (b : X → ℚ) (v : Root X)
    (R U A : Finset X) (hb : ∀ x, 0 ≤ b x) :
    (if Disjoint A U ∧ outward E U (A ∪ U) then cappedDirect E b v.edge R (A ∪ U)
      else 0) ≤ ∑ g ∈ matchings R, (if tails g ⊆ U ∧ Disjoint U R then
        cappedDirect E b v.edge (U ∪ residual R g) A else 0) * edges v.edge R g := by
  by_cases h : (Disjoint A U ∧ outward E U (A ∪ U)) ∧ Disjoint (A ∪ U) R
  · rw [if_pos h.1,cappedDirect,if_pos h.2]
    apply (direct_split E b v A U (A ∪ U) R hb h.1.2 h.2).trans
    refine sum_le_sum fun g _ => le_of_eq ?_
    obtain ⟨da,du⟩ := disjoint_union_left.mp h.2
    have dr : Disjoint A (U ∪ residual R g) :=
      disjoint_union_right.mpr ⟨h.1.1,da.mono_right (filter_subset _ _)⟩
    simp only [du,and_true,cappedDirect,if_pos dr,union_assoc]
  · have hz : (if Disjoint A U ∧ outward E U (A ∪ U) then
        cappedDirect E b v.edge R (A ∪ U) else 0) = 0 := by
      split
      next hp => exact if_neg (fun d => h ⟨hp,d⟩)
      next => rfl
    rw [hz]
    refine sum_nonneg fun g _ => mul_nonneg ?_ (edges_nonneg v R g)
    unfold cappedDirect
    split_ifs
    · exact sum_nonneg fun f _ => charge_nonneg hb v.hd _ _
    all_goals exact le_rfl
variable {X : Type} [Fintype X] [DecidableEq X]
open scoped Classical

theorem flat_step (E : X → X → Prop) (b : X → ℚ) (v : Root X) (vs : List (Root X))
    (R : Finset X) (hb : ∀ x, 0 ≤ b x) :
    flat E b v.edge (v :: vs) R ≤ v.step (flat E b v.edge vs) R := by
  simp only [flat,integrate,Root.step,sum_mul]
  rw [sum_comm (s := matchings R)]
  refine sum_le_sum fun U _ => ?_
  let G := fun (g : R → Option X) (A : Finset X) =>
    if tails g ⊆ U ∧ Disjoint U R then cappedDirect E b v.edge (U ∪ residual R g) A else 0
  apply (mul_le_mul_of_nonneg_left (integrate_le_sum E vs (matchings R)
    (edges v.edge R) _ G (fun A => capped_split E b v R U A hb)) (v.hc U)).trans
  rw [mul_sum]
  refine sum_le_sum fun g _ => le_of_eq ?_
  by_cases p : tails g ⊆ U ∧ Disjoint U R <;> simp [G,p,mul_assoc]

theorem matching_snoc (vs : List (Root X)) (v : Root X) (K : Finset X → ℚ) :
    matchingSum (vs ++ [v]) K = v.step (matchingSum vs K) := by
  induction vs generalizing K <;> simp [matchingSum, *]

theorem flat_le (E : X → X → Prop) (b : X → ℚ) (e : X → X → ℚ)
    (vs : List (Root X)) (hb : ∀ x, 0 ≤ b x) (common : ∀ v ∈ vs, v.edge = e)
    (R : Finset X) : flat E b e vs R ≤ matchingSum vs.reverse (plain b) R := by
  induction vs generalizing R with
  | nil => simp [flat_nil,matchingSum]
  | cons v vs ih =>
    have he := common v (by simp)
    subst e
    rw [List.reverse_cons,matching_snoc]
    apply (flat_step E b v vs R hb).trans
    have h := ih (fun u hu => common u (List.mem_cons_of_mem _ hu))
    simpa only [one_mul] using v.step_le (flat E b v.edge vs)
      (matchingSum vs.reverse (plain b)) 1 (by simpa only [one_mul] using h) R

#print axioms flat_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
