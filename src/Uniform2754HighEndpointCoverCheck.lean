/-
Kernel checks that the cover transcription matches the table.

`Uniform2754HighEndpointCoverDP.lean` defines `coverCount`; the obligation is
that it reproduces the generator's integer column on the table, which direct
evaluation cannot reach in full: the table
reaches 217600661452791896000881510169420467965540 and the dynamic program
runs over 2048 positions, so the whole column is far out of kernel reach.

This module proves the part that is in reach, in the kernel, with no
`native_decide`.  `countFrom` is a plain recursion with no memoisation, so the
cost of `coverCount c k` grows like 11^(c+k) -- eleven arcs are usable at each
position.  That puts `c = 0`, `k ≤ 5` inside a couple of minutes each and
everything beyond it outside; the alias columns begin at `k = 11` for `c = 1`
and `k = 10` for `c = 2`, so none of them can be reached this way.

It is kept separate from `CoverDP.lean`, and imported by nothing, so that the
cost is opt-in: these `decide +kernel` calls dominate the endpoint chain.

The module stops at `k = 3` for a memory reason, not a time one, and the cost
is entirely in the `coverCount` evaluations: `coeff 0 4 = 8` takes 15 s, while
`coverCount 0 4 = 8` took 112 s and 253 s on two runs here.  Each
`coverCount 0 k = v` for `k ≤ 5` does check on its own in a fresh process --
83 s, 112 s and 107 s for `k = 3, 4, 5` -- but the kernel retains each
evaluated term, so three or four of them in one module were killed for memory
at about 200 s under this container's 15 GiB.  `coverCount 0 4 = 8` and
`coverCount 0 5 = 27` are therefore recorded here as checked standalone, not as
theorems of this module; on a larger host they belong in `dpAgrees_zero_le_*`,
which is why that lemma is stated with an explicit bound rather than a fixed
list.

No `sorry`.
-/
import Uniform2754HighEndpointCoverDP

namespace Uniform2754
namespace EndCoverCheck

open Uniform2754.EndCoverDP Uniform2754.EndCovers

set_option maxRecDepth 1000000

/-- The table's values at `c = 0`, `k = 2` to `5`, for the chain below. -/
theorem coeff_zero_two : coeff 0 2 = 1 := by decide +kernel
theorem coeff_zero_three : coeff 0 3 = 3 := by decide +kernel
theorem coeff_zero_four : coeff 0 4 = 8 := by decide +kernel

/-- The covers, counted from the arc chains. -/
theorem coverCount_zero_two : coverCount 0 2 = 1 := by decide +kernel
theorem coverCount_zero_three : coverCount 0 3 = 3 := by decide +kernel
-- `coverCount 0 4 = 8` and `coverCount 0 5 = 27` check standalone; see above.

/-- The table agreement restricted to where direct evaluation reaches; greimela-73's
`dpAgrees_table` proves it on the whole table through a memoised form.  `k = 2` is worth
singling out: `mark0.txt` never prints that entry, because the generator
filters on `k + c ≥ 3`, so it is one the table could only have got right by
being derived from the dynamic program rather than from the printed file. -/
theorem dpAgrees_zero_le_three : ∀ k ≤ 3, coverCount 0 k = coeff 0 k := by
  intro k hk
  interval_cases k
  · rfl
  · rfl
  · rw [coverCount_zero_two, coeff_zero_two]
  · rw [coverCount_zero_three, coeff_zero_three]

#print axioms dpAgrees_zero_le_three
#print axioms coverCount_zero_three

end EndCoverCheck
end Uniform2754
