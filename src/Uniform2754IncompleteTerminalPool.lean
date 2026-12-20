import Uniform2754IncompleteTerminalTiles
import Uniform2754IncompleteGuardPool
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
variable {H : Type} [Fintype H] [DecidableEq H]

def fixedBill (e : H → Bool) (y : GuardTile.Bits × (H → GuardTile.Tile)) : ℚ :=
  (∏ i, GuardTile.siteWeight (e i) (y.2 i).1) * (GuardTile.guardMass (0,y.1) y.2 / 4)

theorem fixedBillNN (e : H → Bool) (y : GuardTile.Bits × (H → GuardTile.Tile)) :
    0 ≤ fixedBill e y :=
  mul_nonneg (prod_nonneg fun _ _ => GuardTile.siteNN _ _)
    (div_nonneg (GuardTile.massNN _ _) (by positivity))

theorem fixedBillAt (e : H → Bool) (y : GuardTile.Bits × (H → GuardTile.Tile))
    (a : ∀ i, GuardTile.active (y.2 i).1) (b : ∀ i, e i = decide ((y.2 i).1 = 0)) :
    fixedBill e y = ((1:ℚ)/4)^Fintype.card H * (GuardTile.guardMass (0,y.1) y.2 / 4) := by
  simp only [fixedBill,b,GuardTile.siteEq (a _),prod_const,card_univ]

theorem fixedPool (e : H → Bool) (small : Fintype.card H ≤ 4) :
    ∑ y, fixedBill e y =
      ((Partial.edges e).factorial : ℚ) * (_root_.Uniform2754.IncompleteRows.fee (Partial.heads e) (Partial.edges e) : ℚ) := by
  rw [←Partial.IncompleteGuard.joint e small,
    ←mul_div_assoc,mul_div_cancel_left₀ _ (by positivity : ((Partial.edges e).factorial : ℚ) ≠ 0)]
  rw [←GuardTile.joint 0,Fintype.sum_prod_type,sum_comm,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [fixedBill,GuardTile.siteWeight,prod_mul_distrib,←mul_sum,←sum_div,GuardTile.tileWeight,
    avg,GuardTile.Bits,Fintype.card_prod,Fintype.card_bool]
  norm_num
  ring

#print axioms fixedPool
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
