/-
Gluing: the priced endpoint rows total the endpoint tick ledger.

`Uniform2754HighEndpointFine.lean` cancels the endpoint weight one row at a
time (`fineRowTicks`, `coarseRowTicks`).  The highLoad assembly needs the sum
over the whole endpoint block, so that `endpointTotal` can be cited as a number
rather than reassembled at the call site.  This file proves that sum.

Why it is not in `Fine.lean`, though that is where it was asked for.  `Fine`
imports `Uniform2754ChainRepairPhysicalPool`, whose closure contains the
`ChainRepairRow` table modules; those need more than 15 GiB on x86-64 Linux, so
`Fine` can only be checked on the 128 GiB host.  The gluing argument needs none
of that: it uses only `EndTable.rowPrice` and `EndTable.endTotal`, both in
`Ticks`.  So it is stated here over arbitrary nonzero weights, which checks on
any host, and applies to `Fine`'s two groupings by instantiating the weights,
since `endpointPriceFine k n j m` unfolds to
`EndTable.endPrice (weightBy fineDest k (n-1)) k.val n j m.val` and
`endpointPrice` likewise with `HighSource.dest`.  It does not use `partBill`.

The indices are plain naturals over exactly `EndTable.cells`, which is
`Icc 0 2 ×ˢ Icc 29 77 ×ˢ Icc 26 35`: widths 0 to 2, loads 29 to 77, dates 26 to
35, split at 32 into the fine and coarse groupings that `programFine` prices.
So the total covers dates 26 to 35 only, as agreed with clyde-highdeep.

No `sorry`.
-/
import Uniform2754HighEndpointTicks

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
namespace Forest.Physical.EndTable
open Finset

/-- One load's endpoint rows, fine dates at weight `wF` and coarse dates at
weight `wC`, collapse to the load's tick total once both weights are nonzero. -/
theorem loadTicks {wF wC : ℚ} (hF : wF ≠ 0) (hC : wC ≠ 0) (k n : ℕ) :
    (∑ j ∈ Icc 26 31, wF * ∑ m : Fin 9, endPrice wF k n j m.val)
      + (∑ j ∈ Icc 32 35, wC * ∑ m : Fin 9, endPrice wC k n j m.val)
      = (∑ j ∈ Icc 26 35, (rowTotal k n j : ℚ)) / 2 ^ 20 := by
  have split : Icc 26 35 = Icc 26 31 ∪ Icc (32:ℕ) 35 := by
    ext j; simp only [mem_union, mem_Icc]; omega
  have disj : Disjoint (Icc 26 31) (Icc (32:ℕ) 35) := by
    rw [disjoint_left]; intro j h1 h2; simp only [mem_Icc] at h1 h2; omega
  rw [split, sum_union disj, add_div, sum_div, sum_div]
  congr 1
  · exact sum_congr rfl fun j _ => rowPrice hF k n j
  · exact sum_congr rfl fun j _ => rowPrice hC k n j

/-- **The endpoint total.**  With every endpoint weight nonzero, the priced
endpoint rows over all widths and loads come to `endTotal` ticks, i.e.
`9449444 / 2^20` microG.  `wF` and `wC` are the fine and coarse weights as
functions of width and load; `Fine` instantiates them with `weightBy fineDest`
and `weightBy HighSource.dest` at `n - 1`. -/
theorem endpointTotalBy (wF wC : ℕ → ℕ → ℚ)
    (hF : ∀ k ∈ Icc 0 2, ∀ n ∈ Icc 29 77, wF k n ≠ 0)
    (hC : ∀ k ∈ Icc 0 2, ∀ n ∈ Icc 29 77, wC k n ≠ 0) :
    ∑ k ∈ Icc 0 2, ∑ n ∈ Icc 29 77,
      ((∑ j ∈ Icc 26 31, wF k n * ∑ m : Fin 9, endPrice (wF k n) k n j m.val)
        + (∑ j ∈ Icc 32 35, wC k n * ∑ m : Fin 9, endPrice (wC k n) k n j m.val))
      = (9449444 : ℚ) / 2 ^ 20 := by
  rw [sum_congr rfl fun k hk => sum_congr rfl fun n hn =>
    loadTicks (hF k hk n hn) (hC k hk n hn) k n]
  simp only [← sum_div]
  congr 1
  have h := endTotal
  unfold cells at h
  rw [sum_product] at h
  simp only [sum_product] at h
  exact_mod_cast h

#print axioms loadTicks
#print axioms endpointTotalBy

end Forest.Physical.EndTable
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
