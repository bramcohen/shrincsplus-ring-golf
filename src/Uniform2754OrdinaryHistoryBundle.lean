import Uniform2754OrdinaryHistoryDiscount
import Uniform2754OrdinaryExactDraw
import Uniform2754OrdinaryHistoryReplay
import Uniform2754OrdinaryHistoryRemaining
import Uniform2754OrdinaryHistoryEvidenceReplay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Draws
open Contacts Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000
structure Bundle (H : Type) where
 choices : Finset (Plan H × ℚ)
 low : ∀ e ∈ choices,0 ≤ e.2
variable {H I : Type} [Fintype H] [DecidableEq H] {S : Finset H}
def safe (A : Bundle H) (S : Finset H) :=
 ∀ e ∈ A.choices,∀ j t,e.1 j=some t → j ∈ S
def value (A : Bundle H) (o : Plan H) :=
 ∑ e ∈ A.choices, if subplan e.1 o then e.2 else 0
omit [Fintype H] [DecidableEq H] in
theorem nonneg (A : Bundle H) (o : Plan H) : 0 ≤ value A o := by
 refine sum_nonneg fun e he => ?_
 split
 · exact A.low e he
 exact le_rfl
def unit : Bundle H where
 choices := {(fun _ => none,1)}
 low := by simp
omit [Fintype H] [DecidableEq H] in
theorem safeUnit : safe unit S := by simp [safe,unit]
omit [Fintype H] [DecidableEq H] in
theorem unitValue (o : Plan H) : value unit o = 1 := by simp [value,unit,subplan]
def join (A B : Bundle H) : Bundle H where
 choices :=
  let s := (A.choices ×ˢ B.choices).filter agree
  (s.image unionOf).image (pool s)
 low := by
  intro i hi
  obtain ⟨o,_,rfl⟩ := mem_image.mp hi
  apply sum_nonneg
  intro v hv
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hv).1).1
  exact mul_nonneg (A.low _ ha) (B.low _ hb)
omit [DecidableEq H] in
theorem safeJoin {A B : Bundle H} (a : safe A S) (b : safe B S) : safe (join A B) S := by
 intro i hi
 obtain ⟨o,ho,rfl⟩ := mem_image.mp hi
 obtain ⟨v,hv,rfl⟩ := mem_image.mp ho
 obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hv).1
 intro j t h
 change unionOf v j = some t at h
 unfold unionOf at h
 split at h
 · rename_i y hy
   exact a _ ha j y hy
 exact b _ hb j t h
omit [DecidableEq H] in
theorem joinValue (A B : Bundle H) (o : Plan H) :
  value (join A B) o = value A o * value B o := by
 let s := (A.choices ×ˢ B.choices).filter agree
 have h := aggregate s (fun i => if subplan i o then 1 else 0)
 simp only [mul_ite,mul_one,mul_zero] at h
 unfold value
 rw [show (join A B).choices = (s.image unionOf).image (pool s) by rfl,h]
 unfold s
 rw [sum_filter,sum_product,sum_mul]
 simp only [mul_sum]
 apply sum_congr rfl
 intro a _
 apply sum_congr rfl
 intro b _
 have m := meetOf (a,b) o
 simp only at m
 unfold payOf
 split_ifs <;> simp_all
abbrev Entry (I H : Type) := Σ _ : I, Plan H × ℚ
def layers (L : Finset I) (A : I → Bundle H) : Finset (Entry I H) :=
 L.sigma fun i => (A i).choices
def planOf (u : Entry I H) := u.2.1
def combine (W : I → ℚ) (E : Finset (Entry I H)) (o : Plan H) : Plan H × ℚ :=
 (o,∑ u ∈ E.filter (fun u => planOf u = o), W u.1 * u.2.2)
def stack (L : Finset I) (A : I → Bundle H) (W : I → ℚ) (l : ∀ i ∈ L,0 ≤ W i) :
    Bundle H where
 choices :=
  let E := layers L A
  (E.image planOf).image (combine W E)
 low := by
  intro e he
  obtain ⟨o,_,rfl⟩ := mem_image.mp he
  apply sum_nonneg
  intro u hu
  obtain ⟨hi,h⟩ := mem_sigma.mp (mem_filter.mp hu).1
  exact mul_nonneg (l _ hi) ((A _).low _ h)
omit [DecidableEq H] in
theorem safeStack {L : Finset I} {A : I → Bundle H} {W : I → ℚ} {l : ∀ i ∈ L,0 ≤ W i}
  (ok : ∀ i ∈ L,safe (A i) S) : safe (stack L A W l) S := by
 intro e he
 obtain ⟨o,ho,rfl⟩ := mem_image.mp he
 obtain ⟨u,hu,rfl⟩ := mem_image.mp ho
 obtain ⟨hi,h⟩ := mem_sigma.mp hu
 exact ok _ hi u.2 h
omit [DecidableEq H] in
theorem stackEval (L : Finset I) (A : I → Bundle H) (W : I → ℚ) (l : ∀ i ∈ L,0 ≤ W i)
  (F : Plan H → ℚ) :
  (∑ e ∈ (stack L A W l).choices,e.2*F e.1) =
  ∑ i ∈ L,W i * ∑ e ∈ (A i).choices,e.2*F e.1 := by
 let E := layers L A
 have inj : Function.Injective (combine W E) := fun _ _ h => congrArg Prod.fst h
 change (∑ e ∈ (E.image planOf).image (combine W E),e.2*F e.1) = _
 rw [sum_image inj.injOn]
 trans ∑ u ∈ E,W u.1*u.2.2*F (planOf u)
 · conv_rhs =>
    rw [←sum_fiberwise_of_maps_to (show ∀ u ∈ E,planOf u ∈ E.image planOf from
     fun u hu => mem_image_of_mem planOf hu)]
   apply sum_congr rfl
   intro i _
   simp only [combine,sum_mul]
   apply sum_congr rfl
   intro u hu
   rw [(mem_filter.mp hu).2]
 unfold E layers
 rw [sum_sigma]
 simp only [mul_sum,planOf,mul_assoc]
omit [DecidableEq H] in
theorem stackValue (L : Finset I) (A : I → Bundle H) (W : I → ℚ) (l : ∀ i ∈ L,0 ≤ W i)
  (o : Plan H) : value (stack L A W l) o = ∑ i ∈ L,W i * value (A i) o := by
 simpa only [value,mul_ite,mul_one,mul_zero] using
  stackEval L A W l (fun p => if subplan p o then 1 else 0)
#print axioms stackValue
#print axioms joinValue
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Draws
