import Uniform2754LateWeightedFrameProof

/-! Combine the coefficient identities through both levels of summation. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Fast.Frame
variable (B : Frame) (C : ℚ) (pos : 0 < B.D.L.val)
include pos

theorem val_extra (i n y : ℕ) :
    (B.extra i n y).val = (B.val C).extra i n y := by
  simp only [extra,Stage.extra,Poly.val_add,Poly.val_scale,Line.val_poly,Line.val_cross,
    val_near B C,val_far B C,val_rate B C pos,apply_ite F.val,val_go B C,F.val_ofN,Nat.cast_zero]
  rfl

theorem val_mode (i m y : ℕ) :
    (B.mode i m y).val = (B.val C).mode i m y := by
  simp only [mode,Stage.mode,Poly.val_scale,apply_ite Poly.val,Poly.val_const,Poly.val_add,
    val_weight B C,val_extra B C pos,apply_ite F.val,val_go B C,F.val_ofN,Nat.cast_zero]
  rfl

theorem val_survivor (i y : ℕ) :
    (B.survivor i y).val = (B.val C).survivor i y := by
  simp only [survivor,Stage.survivor,apply_ite Poly.val,Poly.val_const,F.val_ofN,Nat.cast_zero,
    Poly.val_sum,val_mode B C pos]
  rfl

theorem val_full (y : ℕ) :
    (B.full y).val = (B.val C).full y := by
  simp only [full,Stage.full,Poly.val_sum,Poly.val_scale,F.val_ofN,val_survivor B C pos]
  rfl

#print axioms val_full
end Fast.Frame
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
