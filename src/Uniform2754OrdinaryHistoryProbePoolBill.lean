import Uniform2754OrdinaryHistoryProbePoolBids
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


namespace BidRow
variable {X I N : Type} {p : X → Path} {w : Path} {q : Vector11}

def draws (v : Vector11 → ℚ) : List (BidRow I p w q) →
    (List (Blend.Draw X Vector11) → ℚ) → ℚ
  | [],f => f []
  | a::L,f =>
    ∑ i ∈ a.choices,a.pay i * ∑ z ∈ a.pool i ×ˢ (univ : Finset PhysicalRanks.Column),
      (∑ j,v j * draws v L (fun y => f ((z.1,z.2,j)::y)))/1020

theorem drawsEq (v : Vector11 → ℚ) (L : List (BidRow I p w q)) (t : SampleIndex)
    (f : List (Blend.Draw X Vector11) → ℚ) :
    draws v L f = Blend.spin v (L.map (fun a => asBlend a t)) f := by
  induction L generalizing f with
  | nil => rfl
  | cons a L ih => simp only [draws,List.map_cons,Blend.spin,ih];rfl

theorem charge [Fintype N] [DecidableEq N] (v : Vector11 → ℚ)
    (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (left : ∀ j a,v (Function.update j 9 a)=v j)
    (right : ∀ j a,v (Function.update j 10 a)=v j)
    (C : N → Center.Row p w) (a : BidRow I p w q)
    (L : List (BidRow I p w q)) (bound : restReady L)
    (cost : ∀ g ∈ a::L,12*g.b ≤ g.M)
    (size : Fintype.card N + (a::L).length ≤ 78) :
    (∑ z : SampleIndex × (N → Rim.Draw Vector11), (scale 0 * Rim.drawMass v z.2) *
      ∑ x ∈ Center.pool C,draws v (a::L)
        (fun y => if Center.suffix (routed (futureRouting q) z.1)
          (fun u => (z.2 u).1) (fun u => (z.2 u).2)
          p (target (futureTargets w q) z.1) x y then 1 else 0)) ≤
      (∏ i,(C i).M) * Signed.mix (((a::L).map fees).map unspent)
        (positiveParts 0 (RimArithmetic.transfer (Fintype.card N))) 0 := by
  have rates : ∀ b ∈ (a::L).map fees,0 ≤ b.1 ∧ 0 ≤ b.2 := by
    intro b hb
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hb
    let t : SampleIndex := ⟨⟨[false,false,false,false],(memWords _ _).mpr rfl⟩,
      ⟨[false,false,false,false],(memWords _ _).mpr rfl⟩,(false,false,⟨0,⟨0,by decide⟩⟩),0,0⟩
    exact ⟨sub_nonneg.mpr (cost g hg),(g.asBlend t).positive⟩
  refine le_trans ?_ (physical w q v tot low left right C
    (fun t => L.map (fun b : BidRow I p w q => asBlend b t)) (fun t => ready L t bound)
    (asBlend a) ((a::L).map fees) (fun t => common (a::L) t) rates (by rw [List.length_map];exact size))
  apply le_of_eq
  apply sum_congr rfl
  intro z _
  simp only [drawsEq v (a::L) z.1,List.map_cons]

#print axioms charge
end BidRow
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
