import ShrinkSmallSeries2752
namespace Uniform2754.Small.Packed.Series.Q5
open FastList
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 60000
private def ws : List Nat := eval% buildSmallWords 5 0x1000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000003303c90d3e797032eaecca64ff4f9198e2a7efa093a5ca1bf0eb0ac10153f000131bf99196f9a83040b2724aad7dd9e48f644f68be1cdba43d5446ed63d4500000b39875ec8b87294af6e0a94f99b920318d3fa9124dc86055ada07c725a30000000563c480e8bb4a6e0fcdaf97626f24a2aad51c555e5ce8dc359ce21823
def val : ℕ → ℕ → ℕ := valOfList ws
def v := lookup val
theorem verified (u b : ℕ) (hu : u=16 ∨ u=32 ∨ u=64) (hb : b<11) :
    test low 5 v u b = true := verifiedOf 5 val hu hb
end Uniform2754.Small.Packed.Series.Q5
