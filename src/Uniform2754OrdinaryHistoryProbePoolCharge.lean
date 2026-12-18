import Uniform2754OrdinaryHistoryProbePoolRate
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
    (m : SampleIndex → ℚ) (C : ∀ t,N → Center.Row p (target d t))
    (mass : ∀ t,m t * Center.total (C t)=scale (Fintype.card N))
include a tot mass


include j0
theorem twoBlockPrice {I : Type} (low : ∀ j,0≤v j) (pos : ∀ t,0 ≤ m t)
    (L : ∀ t,List (Blend I p (target d t))) (bound : ∀ t,Blend.reserved (L t))
    (special : ∀ t,Blend I p (target d t))
    (A : List (ℚ × ℚ)) (commonRates : ∀ t,(special t :: L t).map Blend.fees=A)
    (rates : ∀ b ∈ A,0 ≤ b.1 ∧ 0 ≤ b.2)
    (e : ℚ) (small : e≤12) (size : Fintype.card N + A.length ≤ 78) :
    (∑ z : SampleIndex × (N → Rim.Draw J), (m z.1 * Rim.drawMass v z.2) *
      ∑ x ∈ Center.pool (C z.1),Blend.spin v (special z.1 :: L z.1)
        (fun y => if Center.suffix (routed r z.1) (fun u => (z.2 u).1) (fun u => (z.2 u).2)
          p (target d z.1) x y then 1 else 0)) ≤
      Signed.mix (A.map (feePad e))
        (positiveParts e (RimArithmetic.transfer (Fintype.card N))) 0 := by
  have zero (z : SampleIndex × (N → Rim.Draw J)) : 0 ≤ m z.1 * Rim.drawMass v z.2 :=
    mul_nonneg (pos _) (by unfold Rim.drawMass; apply prod_nonneg; intro i _; exact div_nonneg (low _) (by norm_num))
  exact Center.physicalNewton j0 v
    (fun z : SampleIndex × (N → Rim.Draw J) => twoMenu (target d z.1))
    (fun _ => twoNeed _) tot low (fun z => m z.1 * Rim.drawMass v z.2) zero
    (fun z => target d z.1) (fun z => routed r z.1)
    (fun z u => (z.2 u).1) (fun z u => (z.2 u).2) (fun z => C z.1)
    (fun z => L z.1) (fun z => bound z.1) (fun z => special z.1)
    A (fun z => commonRates z.1) rates e small _
    (fun k hk => sampleRate j0 a tot m C mass k (by omega))

#print axioms twoBlockPrice
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
