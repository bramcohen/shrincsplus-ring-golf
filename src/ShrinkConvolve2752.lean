import ShrinkCore2752

/-! Shrink2752.md, One final division. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon.Convolution
set_option autoImplicit false
set_option maxHeartbeats 1800000

set_option maxRecDepth 24000
set_option exponentiation.threshold 100000

def convolve (capN : Nat) (next : PairBank) (k x y m older s : Nat)
    (es : List CompactEdge) : Nat × Nat :=
  let v := core (successor capN next k x y m older) es
  if v.1 < R144 then
    (v.1, (v.2.2+v.2.1*rep144 70) / R144^(19+s) % R144^48)
  else edgesAcc capN next panelOnes panelMask k x y m older s es

theorem convolve_eq (capN : Nat) (next : PairBank) (k x y m older s : Nat)
    (es : List CompactEdge) (hs : s < 4)
    (he : ∀ e ∈ es, Ready (successor capN next k x y m older) e) :
    convolve capN next k x y m older s es =
      edgesAcc capN next panelOnes panelMask k x y m older s es := by
  obtain ⟨h1,h2⟩ := core_cut capN next k x y m older s es hs he
  unfold convolve
  dsimp only
  split
  next ha =>
    rw [panel_units 70, cut_read h2 ha, ← h1]
  next => rfl

#print axioms convolve_eq
end Uniform2754.ChainDetailed.Product.CellCommon.Convolution
