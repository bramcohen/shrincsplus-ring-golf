import Alias29ContactsMixCounts
namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
open Finset RateAudit Contacts Contacts.Masks
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def secondCond (k r : ℕ) :=
  ∑ i : Column, ∑ j : Column, uniform i * uniform j *
    ∑ m : Mask, ∑ n : Mask, Masks.sign m * Masks.sign n *
    (price (twoKey i j m n) 1 0 ^ k * price (twoKey i j m n) 0 (1/6) ^ r)

variable {K H : Type} [Fintype K] [Fintype H]
def centered (K H : Type) : K ⊕ H → ℚ := Sum.elim (fun _ => 1) (fun _ => 0)
def edge (K : Type) (p : H → ℚ) : K ⊕ H → ℚ := Sum.elim (fun _ => 0) (fun h => p h/6)

theorem basisCost (c : HitKey) :
    (∏ h : K ⊕ H, price c (centered K H h) (edge K (fun _ => 1) h)) =
      price c 1 0 ^ Fintype.card K * price c 0 (1/6) ^ Fintype.card H := by
  rewrite [Fintype.prod_sum_type]
  simp only [centered,edge,Sum.elim_inl,Sum.elim_inr,prod_const,card_univ]

theorem centeredFirst (x : Site) :
    singlePrice x (centered K H) (edge K (fun _ => 1)) =
      firstCond (Fintype.card K) (Fintype.card H) := by
  unfold singlePrice firstCond
  simp_rw [onePrice,basisCost]

theorem centeredSecond (x : Site) :
    pairPrice x (centered K H) (edge K (fun _ => 1)) =
      secondCond (Fintype.card K) (Fintype.card H) := by
  unfold pairPrice secondCond
  simp_rw [twoPrice,basisCost]

theorem validFill (x : Site) (a p : ℚ) (ha : 0 ≤ a) (hp : 0 ≤ p) (e : a+6*p=1) :
    Bounds x (fill x a p) a p := by
  have z : 1-a-6*p=0 := by linarith
  refine ⟨?_,fillSum ..,(fillCenter ..).le,?_,e.le⟩
  · intro s; unfold fill;split_ifs <;> linarith
  · intro s h
    have ne : s≠x := by rintro rfl;exact (regionEnd _).1 h
    simp [fill,h,ne,z]

theorem centeredRange (k r : ℕ) : 0 ≤ secondCond k r ∧ secondCond k r ≤ firstCond k r ∧
    firstCond k r ≤ 1 := by
  let a := centered (Fin k) (Fin r)
  let p := edge (Fin k) (fun _ : Fin r => (1:ℚ))
  let w h := fill 0 (a h) (p h)
  have b (h) : Bounds 0 (w h) (a h) (p h) := by
    apply validFill <;> cases h <;> norm_num [a,p,centered,edge]
  let μ := suffixLaw b
  have e₁ : μ.ev (fraction 0) = firstCond k r := by
    have e := suffixMoment b 1
    rewrite [firstFlat 0 _ p (fun h => fillFlat ..)] at e
    simpa only [pow_one,w,fillCenter,a,p,centeredFirst,Fintype.card_fin] using e
  have e₂ : μ.ev (fun i => (fraction 0 i)^2) = secondCond k r := by
    have e := suffixMoment b 2
    rewrite [secondFlat 0 _ p (fun h => fillFlat ..)] at e
    simpa only [w,fillCenter,a,p,centeredSecond,Fintype.card_fin] using e
  rewrite [←e₁,←e₂]
  unfold Law.ev
  refine ⟨sum_nonneg fun i _ => mul_nonneg (μ.pos i) (sq_nonneg _),?_,?_⟩
  · refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (μ.pos i)
    simp only [sq]
    exact mul_le_of_le_one_right (fractionPos _ _) (fractionLe _ _)
  · exact le_trans (sum_le_sum fun i _ =>
      mul_le_of_le_one_right (μ.pos i) (fractionLe _ _)) μ.unit.le

#print axioms centeredRange
end
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
