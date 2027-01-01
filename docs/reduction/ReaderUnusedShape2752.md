# Replace one unused FullLow bank with an upper bound

W21.74 at 1430b5574. In Uniform2752FinalPProductFullLowDefs
drop kt3 and lowBank3. Keep both guards of fullLow unchanged.
Replace just the branch for 3 with R768. Omit FullLowShape3.
Keep the dense planes and all shared Spill proofs. Keep the
other five exact certificates. In FullLowV2 export only the
upper bound, with exactly the old interface.

~~~lean
namespace Uniform2754.ChainDetailed.Product
open Short2755.Primary.RootGame.Alias29

theorem unused_three (u b : ℕ) (hu : u = 16 ∨ u = 32) :
    Uniform2754.Small.Packed.shape u b ≠ 3

theorem fullLow_template_le (s : ℕ) (hs : s < 6) (k m : ℕ)
    (hk : k + m ≤ 28) (i : ℕ) (hi : i ≤ k + m) :
    Reentry.ChainBins.Spill.template s k m i ≤ fullLow s k m i
end Uniform2754.ChainDetailed.Product
~~~

For the first statement split at b = 0, b = 1, 2 ≤ b < 8
and 8 ≤ b. The values are 0, either 1 or 2, 4 and 5 by
SmallBank.skip and shape in Uniform2754.Small.Packed. This
covers all blocks, including those outside the checking loop.
At u = 64 and b = 1 the value is 3, so the restriction matters.

For the second statement split s using hs. In five branches
take .le of fullLow_template_eq_s at hk and hi. At s = 3
rewrite both guards with natLeBool_iff.mpr at hk and hi,
reduce the match and use (templateBound28 3 k m i hk).le.
There is no bounded768 test on this branch. Such a test would
fail since it uses strict comparison. In particular the old
universal equality is false even at s = 3 and k = m = i = 0
by the strict inequality templateBound28 itself.

## Use and price

The only use of the unsuffixed fullLow_template_eq in the
source at this revision is inside the upper-bound wrapper
apart from documentation and the axiom print. Remove the
equality and its print together. The hlow inputs in ScalarV2,
StepsR5, StepsR8 and StepsR8N retain their old types. In
ScalarAllV2 the Product cell bounds force k.val = 0 or 1,
so Event.width k = 16 or 32. Both yInt and checkCellRadii
read fullLow at shape u b and thus give the same numbers at
every argument used by those 40 cells. This covers the 33
retained cells as well. No bound on the center count beyond
the old checks is needed. No promise of successful scalar
decisions at other widths is made.

Relative to W21.55 and W21.66 allow 2000 extra bytes for the
adapter without crediting any removed text (the original
Shape3 module was 5116 stripped bytes in sizes.tsv). Keep all
regeneration costs and launches charged. From 310.81 body CPU
seconds subtract the W21.66 gross attribution
310.81 × (1 − 133168 / 469365) / 2 = 111.313572 seconds.
Allow 9.496428 seconds for integration and retain the full
W21.66 reserve. Incremental sensitivity −190 CPU seconds,
zero μG. Without W21.66 the same integration allowance leaves
over 301 seconds. Under the serial assumptions of W21.73 add
380 worker seconds to the margins with launches fixed. For
283 launches this gives 788.474796 seconds spare for nine
plus E and 303.250204 seconds short for 45. Confirm replacement
and actual resource deltas by queued builds before booking.
Do not claim a separate credit for removing a singleton.
