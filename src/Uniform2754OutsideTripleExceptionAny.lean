import Uniform2754OutsideTripleExceptionGroup
import Uniform2754OutsideTripleFiveLocal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}
    {F : Finset (Fin n)}

theorem groupRemaining (rate : remainingRates k t r W F) (v : ↥F → Ticket) :
    remainingRates k t r (groupWeight W F v) F := by
  intro e he
  obtain ⟨p,pos,cost,loc⟩ := rate e he
  refine ⟨p,pos,cost,?_⟩
  intro j hj a
  have same (x : Ticket) : groupView F (update a j x) = groupView F a := by
    funext i
    exact update_of_ne (show i.val ≠ j from fun h => hj (h ▸ i.property)) _ _
  simp only [groupWeight,same]
  by_cases eq : groupView F a = v
  · simp only [if_pos eq]
    exact loc j hj a
  simp only [if_neg eq,ite_self,sum_const_zero,mul_zero,le_refl]

theorem aggregateAny {c : ℚ} (nn : ∀ a,0 ≤ W a) (rate : remainingRates k t r W F)
    (P : Bucket n → Prop)
    (stable : ∀ a v : Bucket n, (∀ j ∈ F,a j = v j) → P v → P a)
    (point : ∀ (v : Bucket n) (U : Bucket n → ℚ), P v →
      (∀ a, 0 ≤ U a) → (∀ j ∈ F, Fixed U j (v j)) → remainingRates k t r U F →
      mass U (fun a => repair t k n a r) ≤ c * ∑ a,U a) :
    mass W (fun a => repair t k n a r ∧ P a) ≤
      c * mass W (P) := by
  rw [groupSum W F,groupSum W F (P),mul_sum]
  apply sum_le_sum
  intro y _
  let U := groupWeight W F y
  by_cases existsOffer : ∃ v, groupView F v = y ∧ P v
  · obtain ⟨v,vw,good⟩ := existsOffer
    have pin (j) (hj : j ∈ F) : Fixed U j (v j) := by
      intro a ne
      apply if_neg
      intro e
      exact ne (congrFun (e.trans vw.symm) ⟨j,hj⟩)
    have hasOffer (a) (ha : U a ≠ 0) : P a := by
      apply stable a v _ good
      intro j hj
      by_contra bad
      exact ha (pin j hj a bad)
    have pos (a) : 0 ≤ U a := ite_nonneg (nn _) le_rfl
    have rhs : mass U (P) = ∑ a,U a := by
      unfold mass
      apply sum_congr rfl
      intro a _
      by_cases ha : U a = 0
      · simp [ha]
      exact if_pos (hasOffer a ha)
    change mass U (fun a => repair t k n a r ∧ P a) ≤ c * mass U (P)
    rw [rhs]
    refine le_trans ?_ (point v U good pos pin (groupRemaining rate y))
    unfold mass
    apply sum_le_sum
    intro a _
    split
    · rename_i h
      rw [if_pos h.1]
    exact ite_nonneg (pos a) le_rfl
  have absent (a) (h : P a) : U a = 0 :=
    if_neg (fun e => existsOffer ⟨a,e,h⟩)
  change mass U (fun a => repair t k n a r ∧ P a) ≤ c * mass U (P)
  have clear (A : Bucket n → Prop) (incl : ∀ a,A a → P a) : mass U A = 0 := by
    unfold mass
    apply sum_eq_zero
    intro a _
    split
    · rename_i h
      exact absent a (incl _ h)
    rfl
  rw [clear (fun a => repair t k n a r ∧ P a) (fun _ h => h.2),
    clear (P) (fun _ h => h),mul_zero]

#print axioms aggregateAny
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
