import ShrinkScalarCore2752

/-! Shrink2752.md, One final division. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon.Convolution
set_option autoImplicit false
set_option maxHeartbeats 1800000

set_option maxRecDepth 24000
set_option exponentiation.threshold 100000

def scalarRead (capN : Nat) (next : PairBank) (k x y m older s : Nat)
    (es : List CompactEdge) : Nat × Nat :=
  let v := scalarCore (successor capN next k x y m older) es
  if v.1 < R144 then
    (v.1, (((v.2.2 <<< (144*19))+v.2.1*rep144 70) >>> (144*(19+s))) &&& panelMask)
  else edgesAcc capN next panelOnes panelMask k x y m older s es

theorem scalarRead_eq (capN : Nat) (next : PairBank) (k x y m older s : Nat)
    (es : List CompactEdge) (hs : s < 4)
    (he : ∀ e ∈ es, Ready (successor capN next k x y m older) e) :
    scalarRead capN next k x y m older s es =
      edgesAcc capN next panelOnes panelMask k x y m older s es := by
  obtain ⟨h1,h2⟩ := scalar_cut capN next k x y m older s es hs he
  unfold scalarRead
  dsimp only
  split
  next ha =>
    have sh (n : Nat) : n <<< (144*19) = R144^19*n := by
      rw [Nat.shiftLeft_eq, Nat.pow_mul, Nat.mul_comm]
    rw [mask_window, sh, panel_units 70, cut_read h2 ha, ← h1]
  next => rfl

#print axioms scalarRead_eq
end Uniform2754.ChainDetailed.Product.CellCommon.Convolution
