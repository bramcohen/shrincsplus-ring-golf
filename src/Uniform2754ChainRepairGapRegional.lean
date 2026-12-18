import Uniform2754ChainRepairGapStems
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Grouped
variable {j : ℕ} {I : Type} (S : Finset I) (L : I → Instance n j)

theorem localCover (P : Ticket → Bucket n → Prop) {c : ℚ} (hc : 1 ≤ c) (p : ℕ)
    (windows : ∀ t∈S,p ≤ need n (j+12) (L t).d.w.depth (L t).d.w.width)
    (represented : ∀ x b,P x b → ∃ t∈S,1 ≤ (L t).mult ∧ (L t).d.beginAt x b) :
    c^p * avg (fun x => probability (P x)) ≤ value S L c := by
  have swap {A : Type} [Fintype A] (f : I → A → ℚ) :
      avg (fun x => ∑ i∈S,f i x)=∑ i∈S,avg (f i) := by unfold avg;rw [sum_comm,sum_div]
  have h : avg (fun x => probability (fun b : Bucket n => P x b)) ≤
      ∑ t∈S,(L t).mult*avg (fun x => probability ((L t).d.beginAt x)) := by
    simp_rw [←avgTimes, ←swap]
    apply avgMono
    intro x
    unfold probability
    simp_rw [←avgTimes, ←swap]
    apply avgMono
    intro b
    have nn (t : I) (_ : t∈S) : 0 ≤ (L t).mult * Masks.ind ((L t).d.beginAt x b) :=
      mul_nonneg (L t).nn (by unfold Masks.ind;split <;> norm_num)
    by_cases he : P x b
    · obtain ⟨t,m,hv,hb⟩ := represented x b he
      exact le_trans (by simpa [Masks.ind,he,hb] using hv) (single_le_sum nn m)
    simpa [Masks.ind,he] using sum_nonneg nn
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ c^p)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [mul_left_comm]
  unfold Plan.weight
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hc (windows t ht)) ?_) (L t).nn
  unfold avg
  exact div_nonneg (sum_nonneg fun _ _ => probNN _) (by positivity)

#print axioms localCover
end Grouped
namespace Forest
variable {j : ℕ} {i : Fin 63} {J : Type} (F : Roster n k j i J)
theorem regional (P : Ticket → Bucket n → Prop)
    (each : ∀ x h,P x h → lengthEvent j i k n h x) {c : ℚ} (hc : 1 ≤ c)
    (reach : ∀ x b,P x b → ∃ a∈F.H,(F.node a).Q x ∧ history (F.node a).A b) :
    c^(need n (j+12) F.w.depth F.w.width) * avg (fun x => probability (P x)) ≤
    Grouped.value univ (entry F) c := by
  apply Grouped.localCover univ (entry F) P hc _ (fun _ _ => le_rfl)
  intro x b g
  obtain ⟨a,m,p,q⟩ := reach x b g
  obtain ⟨y,hy,h⟩ := pieces j i k x b (each x b g)
  let z : Row F := ⟨(a,y,sideLists n j i k x y b),(record F ..).mpr ⟨m,hy,x,p,listed n j i k x y h⟩⟩
  exact ⟨z,mem_univ _,le_rfl,p,q,(F.node a).coherent x _ p (spec F z).2.2.choose_spec.1,
    h,follows n j i k x y h⟩

#print axioms regional
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

