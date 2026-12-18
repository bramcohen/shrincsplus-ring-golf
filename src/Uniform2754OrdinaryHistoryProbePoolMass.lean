import Uniform2754OrdinaryHistoryProbePoolCharge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


variable {J N X : Type} [Fintype N] [DecidableEq N] [Fintype J] [DecidableEq J]
    {p : X → Path} {v : J → ℚ} {r : Routing J} {d : Targets J}
    (j0 : J) (a : Aligned d v r) (tot : ∑ j,v j=1)
    (C : ∀ t,N → Center.Row p (target d t))
    (M : ℚ) (mass : ∀ t,(∏ i,(C t i).M)=M)
include a tot mass


include j0
theorem pricedMass {I : Type} (low : ∀ j,0 ≤ v j)
    (L : ∀ t,List (Blend I p (target d t))) (bound : ∀ t,Blend.reserved (L t))
    (special : ∀ t,Blend I p (target d t))
    (A : List (ℚ × ℚ)) (commonRates : ∀ t,(special t :: L t).map Blend.fees=A)
    (rates : ∀ b ∈ A,0 ≤ b.1 ∧ 0 ≤ b.2)
    (e : ℚ) (small : e≤12) (size : Fintype.card N + A.length ≤ 78) :
    (∑ z : SampleIndex × (N → Rim.Draw J), (scale 0 * Rim.drawMass v z.2) *
      ∑ x ∈ Center.pool (C z.1),Blend.spin v (special z.1 :: L z.1)
        (fun y => if Center.suffix (routed r z.1) (fun u => (z.2 u).1) (fun u => (z.2 u).2)
          p (target d z.1) x y then 1 else 0)) ≤
      M * Signed.mix (A.map (feePad e))
        (positiveParts e (RimArithmetic.transfer (Fintype.card N))) 0 := by
  by_cases h : M=0
  · have empty (t : SampleIndex) : Center.pool (C t) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have pos : (0:ℚ) < ((Center.pool (C t)).filter fun y =>
          Center.words p y = Center.words p x).card :=
        Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
      have impossible := pos.trans_le (Center.fiber (C t) (Center.words p x))
      simp only [Center.total,prod_div_distrib,mass,h,zero_div,lt_self_iff_false] at impossible
    simp only [h,empty,sum_empty,mul_zero,sum_const_zero,zero_mul,le_refl]
  let u : SampleIndex := ⟨⟨[false,false,false,false],(memWords _ _).mpr rfl⟩,
    ⟨[false,false,false,false],(memWords _ _).mpr rfl⟩,(false,false,⟨0,⟨0,by decide⟩⟩),0,0⟩
  have pos : 0 < M := by
    apply lt_of_le_of_ne _ (Ne.symm h)
    rw [←mass u]
    exact prod_nonneg fun i _ => (Nat.cast_nonneg _).trans (sparseCount (C u i).cap)
  let m : SampleIndex → ℚ := fun _ => scale 0 / M
  have full (t : SampleIndex) : m t * Center.total (C t) = scale (Fintype.card N) := by
    rw [Center.total,prod_div_distrib,mass,prod_const,card_univ]
    unfold m scale
    field_simp
  have cheap := twoBlockPrice j0 a tot m C full low
    (fun _ => div_nonneg (by unfold scale; positivity) pos.le) L bound special A commonRates rates e small size
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cheap pos.le)
  rw [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro z _
  conv_rhs => rw [←mul_assoc,←mul_assoc,show M * m z.1=scale 0 from mul_div_cancel₀ _ h]

#print axioms pricedMass
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
