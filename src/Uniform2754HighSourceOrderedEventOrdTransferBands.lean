import Uniform2754HighSourceOrderedEventOrdTransferLayout

/-! With the parent types fixed, only the multiplicities of the
hidden sites vary. Their excess counts are injective coordinates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace RequestForest
open ForestMass

variable {s : Slice} {x y : RequestRow}

theorem mark_iff (hx : Separated s x) (i : Site) :
    i ∈ x.marks ↔ i ∉ s ∧ supplyOf s x i = .single := by
  by_cases h : i ∈ s
  · simp [h,hx.root i h]
  by_cases hm : i ∈ x.marks
  · simp [h,hm,supplyOf]
  simp only [supplyOf,h,hm,false_or,if_false]
  split <;> simp

theorem hidden_iff (hx : Separated s x) (i : Site) :
    x.hidden i ≠ 0 ↔ supplyOf s x i = .hidden := by
  by_cases h : i ∈ s ∨ i ∈ x.marks
  · simp [supplyOf,h,hx.zero i h]
  by_cases hz : x.hidden i = 0 <;> simp [supplyOf,h,hz]

theorem beyond_inj (hx : Separated s x) (hy : Separated s y)
    (hd : supplyOf s x = supplyOf s y) (hm : beyond x = beyond y) : x = y := by
  have h₁ : x.marks = y.marks := by
    ext i
    rw [mark_iff hx,mark_iff hy,hd]
  have h₂ : x.hidden = y.hidden := by
    funext i
    have he : x.hidden i ≠ 0 ↔ y.hidden i ≠ 0 := by rw [hidden_iff hx,hidden_iff hy,hd]
    have hc := congrFun hm i
    unfold beyond at hc
    omega
  cases x
  cases y
  exact congrArg₂ RequestRow.mk h₁ h₂

theorem beyond_mem (hx : Separated s x) (M : Site → ℕ) (hm : ∀ i, x.hidden i ≤ M i) :
    beyond x ∈ Fintype.piFinset (fun i => indices (supplyOf s x i) (M i)) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have h := hidden_iff hx i
  specialize hm i
  cases hd : supplyOf s x i <;> rw [hd] at h <;> simp [indices,beyond] at h ⊢ <;> omega

#print axioms beyond_inj
#print axioms beyond_mem
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
