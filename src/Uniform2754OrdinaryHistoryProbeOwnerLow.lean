import Uniform2754OrdinaryHistoryProbeOwnerExpansion
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

theorem valueLow (a : BidRow I p w q) (i : I) : ((a.pool i).card:ℚ) ≤ a.mass i := by
  let t : SampleIndex := ⟨⟨[false,false,false,false],(Tree.memWords _ _).mpr rfl⟩,
    ⟨[false,false,false,false],(Tree.memWords _ _).mpr rfl⟩,(false,false,⟨0,⟨0,by decide⟩⟩),0,0⟩
  exact ((a.asBlend t).row i).law.mass.trans (a.major i)

theorem rowLow (a : BidRow I p w q) : 0 ≤ a.M :=
  sum_nonneg fun i hi => mul_nonneg (a.low i hi) ((Nat.cast_nonneg _).trans (valueLow a i))

theorem drawsCap (v : Vector11 → ℚ) (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (L : List (BidRow I p w q)) (f : List (Blend.Draw X Vector11) → ℚ)
    (bound : ∀ y,f y ≤ 1) :
    BidRow.draws v L f ≤ (L.map BidRow.M).prod := by
  induction L generalizing f with
  | nil => exact bound []
  | cons a L ih =>
    let m := (L.map BidRow.M).prod
    have mp : 0 ≤ m := List.prod_nonneg (fun z hz => by
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp hz
      exact rowLow d)
    rw [BidRow.draws,List.map_cons,List.prod_cons,BidRow.M,sum_mul]
    apply sum_le_sum
    intro i hi
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (a.low i hi)
    refine le_trans (b:=∑ _ ∈ a.pool i ×ˢ (univ : Finset PhysicalRanks.Column),m/1020) ?_ ?_
    · apply sum_le_sum
      intro z _
      apply div_le_div_of_nonneg_right _ (by norm_num)
      refine le_trans (b:=∑ j,v j*m) ?_ ?_
      · exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (ih _ (fun y => bound ((z.1,z.2,j)::y))) (low _)
      rw [←sum_mul,tot,one_mul]
    rw [sum_const,nsmul_eq_mul,card_product,card_univ,PhysicalRanks.cardColumn,Nat.cast_mul]
    refine le_trans (b:=((a.pool i).card:ℚ)*m) ?_ (mul_le_mul_of_nonneg_right (valueLow _ _) mp)
    norm_num
    <;> linarith

#print axioms drawsCap
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
