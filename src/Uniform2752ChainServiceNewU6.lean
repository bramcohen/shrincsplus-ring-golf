import Alias29SearchRates
import Uniform2752BridgeStrict
set_option autoImplicit false

/-! 2,752 port of `Uniform2754ChainServiceNewU6` (owner tier 6), parametric.

2,753 original: `J : Jn` (a bill whose 9 numbers are generated), `root : rtU za zn J (full 200 v1) (full 200 v1) = true`
and `fee : (J.R + 2^40+1)*10^10 <= pwL za 16 n * sr` by `decide +kernel`, with the 2,753 numerals
`n = [30989, 34475, 45337]` (tier 4, 5, 6) and `sr = 11867019031 = newSR 0`.

Finding: the lists `Uniform2754.U6.v1 ...` that `root` is checked against are the 2,754 ones, used UNCHANGED by the
2,753 module; they do not depend on `B`, `sr` or the fee, only on `z`, the owner tree and `lev`.  Hence for 2,752 the
level tables are reused as they are and only `J` (through `J.B = KH * strict.NS 0`, then `yn, yu, E0, E1, R0, R`),
the fee exponent `n` and `sr = Uniform2752.Bridge.strict.SR 0 = 11921100467` change.
`Root` bundles exactly these inputs; the instantiating module supplies `J`, `n`, `sr` produced by the generator
(`specs/reuse2752-chainnew-numeric.md`, section U) and proves the two fields by `decide +kernel` on 64-bit and
`2^144`-size arithmetic only (no table literal appears in the statement).
NOT compiled (no toolchain). -/
namespace Uniform2752.Service.Fee.U6
open Alias29.SearchCost

/-- Inputs of the tier-6 owner price: the bill `J`, the last table `v1`, the exponent `n`, the skip ratio `sr`. -/
structure Root (v1 : List ℕ) where
  J : Jn
  n : ℕ
  sr : ℕ
  hB : J.B = 2 ^ 24 / 131 * Uniform2752.Bridge.strict.NS 0
  small : n < 2 ^ 16
  root : rtU 18446798701602677371 18446798701602677395 J (full 200 v1) (full 200 v1) = true
  fee : (J.R + 2 ^ 40 + 1) * 10 ^ 10 ≤ pwL 18446798701602677371 16 n * sr

end Uniform2752.Service.Fee.U6
