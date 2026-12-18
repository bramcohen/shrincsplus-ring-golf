import Uniform2754OutsideTripleExceptionPin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}
    {F : Finset (Fin n)}

def OtherRates (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ) (F : Finset (Fin n)) :=
  ∀ e ∈ tokens, lower e < 512 → ∃ p : Fin n → ℚ, (∀ j,0 ≤ p j) ∧
    (∑ j ∈ univ \ F,p j) ≤ 30/2048 ∧ ∀ j,j ∉ F → Local k t r W j e (p j)

theorem otherRow (nn : ∀ a,0 ≤ W a) (rate : OtherRates k t r W F)
    {S L} (ok : Available S L) (e : Token) (he : e ∈ tokens) (l : lower e < 512) :
    (∑ i ∈ S \ F, mass W (realizes k t r ((e,i)::L))) ≤
      30/2048 * mass W (realizes k t r L) := by
  obtain ⟨p,pos,cost,loc⟩ := rate e he l
  refine le_trans (sum_le_sum fun i hi =>
    localized ok (mem_sdiff.mp hi).1 (loc i (mem_sdiff.mp hi).2)) ?_
  rw [←sum_mul]
  have sub : S \ F ⊆ univ \ F :=
    fun i h => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp h).2⟩
  exact mul_le_mul_of_nonneg_right
    ((sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pos i)).trans cost)
    (sum_nonneg fun a _ => ite_nonneg (nn a) le_rfl)

def groupView (F : Finset (Fin n)) (a : Bucket n) : ↥F → Ticket :=
  fun i => a i.val

def groupWeight (W : Bucket n → ℚ) (F : Finset (Fin n)) (v : ↥F → Ticket)
    (a : Bucket n) := if groupView F a = v then W a else 0

theorem groupRates (rate : OtherRates k t r W F) (v : ↥F → Ticket) :
    OtherRates k t r (groupWeight W F v) F := by
  intro e he lo
  obtain ⟨p,pos,cost,loc⟩ := rate e he lo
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

theorem groupSum (W : Bucket n → ℚ) (F : Finset (Fin n)) (A : Bucket n → Prop) :
    mass W A = ∑ v : ↥F → Ticket, mass (groupWeight W F v) A := by
  unfold mass
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases h : A a <;> simp [h,groupWeight]

def allOffered (k : Fin 3) (t : ℕ) (r : Ticket) (F : Finset (Fin n)) (a : Bucket n) :=
  ∀ i ∈ F, Used (Event.tapes k a) (Event.path k r) (t+1) i

theorem aggregateOffers {c : ℚ} (nn : ∀ a,0 ≤ W a) (rate : OtherRates k t r W F)
    (point : ∀ (v : Bucket n) (U : Bucket n → ℚ), allOffered k t r F v →
      (∀ a, 0 ≤ U a) → (∀ j ∈ F, Fixed U j (v j)) → OtherRates k t r U F →
      mass U (fun a => repair t k n a r) ≤ c * ∑ a,U a) :
    mass W (fun a => repair t k n a r ∧ allOffered k t r F a) ≤
      c * mass W (allOffered k t r F) := by
  rw [groupSum W F,groupSum W F (allOffered k t r F),mul_sum]
  apply sum_le_sum
  intro y _
  let U := groupWeight W F y
  by_cases existsOffer : ∃ v, groupView F v = y ∧ allOffered k t r F v
  · obtain ⟨v,vw,good⟩ := existsOffer
    have pin (j) (hj : j ∈ F) : Fixed U j (v j) := by
      intro a ne
      apply if_neg
      intro e
      exact ne (congrFun (e.trans vw.symm) ⟨j,hj⟩)
    have hasOffer (a) (ha : U a ≠ 0) : allOffered k t r F a := by
      intro j hj
      have eq : a j = v j := by by_contra bad; exact ha (pin j hj a bad)
      have u := good j hj
      simpa only [Used,Event.tapes,eq] using u
    have pos (a) : 0 ≤ U a := ite_nonneg (nn _) le_rfl
    have rhs : mass U (allOffered k t r F) = ∑ a,U a := by
      unfold mass
      apply sum_congr rfl
      intro a _
      by_cases ha : U a = 0
      · simp [ha]
      exact if_pos (hasOffer a ha)
    change mass U (fun a => repair t k n a r ∧ allOffered k t r F a) ≤ c * mass U (allOffered k t r F)
    rw [rhs]
    refine le_trans ?_ (point v U good pos pin (groupRates rate y))
    unfold mass
    apply sum_le_sum
    intro a _
    split
    · rename_i h
      rw [if_pos h.1]
    exact ite_nonneg (pos a) le_rfl
  have absent (a) (h : allOffered k t r F a) : U a = 0 :=
    if_neg (fun e => existsOffer ⟨a,e,h⟩)
  change mass U (fun a => repair t k n a r ∧ allOffered k t r F a) ≤ c * mass U (allOffered k t r F)
  have clear (A : Bucket n → Prop) (incl : ∀ a,A a → allOffered k t r F a) : mass U A = 0 := by
    unfold mass
    apply sum_eq_zero
    intro a _
    split
    · rename_i h
      exact absent a (incl _ h)
    rfl
  rw [clear (fun a => repair t k n a r ∧ allOffered k t r F a) (fun _ h => h.2),
    clear (allOffered k t r F) (fun _ h => h),mul_zero]

#print axioms aggregateOffers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
