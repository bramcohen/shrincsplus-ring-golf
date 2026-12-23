import Uniform2754PackHdrSite40
import Alias29TreeLeafBase

/-! UNTESTED. Equal masked sites of two WOTS leaf headers with legal leaf and nonce determine the layer. -/
namespace Alias29.Images.FieldTree

/-- UNTESTED. Equal low 40 bits of two WOTS leaf headers give equal layers, equal leaves and equal nonces, whatever
the two high masks are. -/
theorem packHdr0_site_layer (l l2 : Fin 4) (lf lf2 nonce nonce2 hi hi2 : Nat)
    (hlf : lf < 4096) (hlf2 : lf2 < 4096) (hn : nonce < 128) (hn2 : nonce2 < 128)
    (e : (packHdr0 0 KIND_WOTS_LEAF l.val lf 0 nonce hi).toNat % 2 ^ 40 =
      (packHdr0 0 KIND_WOTS_LEAF l2.val lf2 0 nonce2 hi2).toNat % 2 ^ 40) :
    l = l2 ∧ lf = lf2 ∧ nonce = nonce2 := by
  rw [packHdr0_low40, packHdr0_low40] at e
  have hl : l.val < 4 := l.isLt
  have hl2 : l2.val < 4 := l2.isLt
  have : l.val = l2.val := by omega
  exact ⟨Fin.ext this, by omega, by omega⟩

#print axioms packHdr0_site_layer
end Alias29.Images.FieldTree
