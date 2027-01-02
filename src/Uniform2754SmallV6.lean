import ShrinkSmallSeries2752
namespace Uniform2754.Small.Packed.Series.Q6
open FastList
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 60000
private def ws : List Nat := eval% buildSmallWords 6 0x1000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000330d49082aff26a0734c0e69578bc92742574ba156b1f91521e94a8da24b40001325bbc0e0da584b7d0f8bcabf3fd06c4fc1de5f674a58a7dcf614454d71400000b655641bc6b65e3ca54c79a5fb05cf9ccdf0f4af1c5107965bd7c86dfd500000008f1ffe6955c64ccc3710102b4e6b7f4aa13bf2e4cb213441d78b9c382
def val : ℕ → ℕ → ℕ := valOfList ws
def v := lookup val
theorem verified (u b : ℕ) (hu : u=16 ∨ u=32 ∨ u=64) (hb : b<11) :
    test low 6 v u b = true := verifiedOf 6 val hu hb
end Uniform2754.Small.Packed.Series.Q6
