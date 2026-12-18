import Uniform2754OrdinaryHistoryProbePoolMass
import Uniform2754OrdinaryHistoryProbePoolConcrete
import Uniform2754OrdinaryHistoryProbePoolEmpty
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


variable {X N I : Type} [Fintype N] [DecidableEq N] {p : X → Path}
    (w : Path) (q : Vector11) (v : Vector11 → ℚ)

def futureCenters (C : N → Center.Row p w) (t : SampleIndex) (i : N) :
    Center.Row p (target (futureTargets w q) t) where
  pool := (C i).pool
  M := (C i).M
  cap := (C i).cap
  center := by
    intro x hx
    exact ((C i).center x hx).trans
      (through36 w t.1 t.2.1 t.2.2.1.1 t.2.2.1.2.1 36 le_rfl).symm

theorem physical (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (left : ∀ j a,v (Function.update j 9 a)=v j)
    (right : ∀ j a,v (Function.update j 10 a)=v j)
    (C : N → Center.Row p w)
    (L : ∀ t,List (Blend I p (target (futureTargets w q) t)))
    (bound : ∀ t,Blend.reserved (L t))
    (special : ∀ t,Blend I p (target (futureTargets w q) t))
    (A : List (ℚ × ℚ)) (commonRates : ∀ t,(special t :: L t).map Blend.fees=A)
    (rates : ∀ b ∈ A,0 ≤ b.1 ∧ 0 ≤ b.2)
    (size : Fintype.card N + A.length ≤ 78) :
    (∑ z : SampleIndex × (N → Rim.Draw Vector11), (scale 0 * Rim.drawMass v z.2) *
      ∑ x ∈ Center.pool C,Blend.spin v (special z.1 :: L z.1)
        (fun y => if Center.suffix (routed (futureRouting q) z.1)
          (fun u => (z.2 u).1) (fun u => (z.2 u).2)
          p (target (futureTargets w q) z.1) x y then 1 else 0)) ≤
      (∏ i,(C i).M) * Signed.mix (A.map unspent)
        (positiveParts 0 (RimArithmetic.transfer (Fintype.card N))) 0 := by
  have h : feePad 0 = unspent := by funext a; simp [feePad,unspent]
  rw [←h]
  exact pricedMass q (futureAligned w q v tot left right) tot (futureCenters w q C)
    (∏ i,(C i).M) (fun _ => rfl) low L bound special A commonRates rates 0 (by decide) size

#print axioms physical
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
