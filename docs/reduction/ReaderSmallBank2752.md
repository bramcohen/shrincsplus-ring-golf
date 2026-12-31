# Remove two shared guard loads on the chosen route only

W21.89 follows W21.88 at a74d7f0a9. Under the prefix
Uniform2752FinalPProduct, target GBankQ7 and GBankQ8 with
suffixes Defs, A and B. Keep the banks for loads 9 through
27 even where one width disappears.

~~~lean
namespace Uniform2754.ChainDetailed.Product.Columns

theorem chosen_load {k : Fin 3} {i : Fin 28} (h : chosen k i) :
    9 ≤ i.val + 1 ∧ i.val + 1 ≤ 27

theorem chosen_load_hit (q : ℕ) (lo : 9 ≤ q) (hi : q ≤ 27) :
    ∃ i : Fin 28, chosen 0 i ∧ i.val + 1 = q

end Uniform2754.ChainDetailed.Product.Columns
~~~

For chosen_load split h. The first interval gives 9…27
and the second 12…25. Conversely choose i with value q−1.
It lies in 8…26, satisfying the first interval, and adding
one recovers q since q is positive. In particular the
deletion of the width-32 case at q=26 does not eliminate
the width-16 guard at that load.

At 6263f64d0 each bank uses the corresponding guardFeeLeaf
and the 32 subtree equations assembled in that load's StepC.
The only case-insensitive GBankQ7 or GBankQ8 text occurrences
in src outside these six modules and their numbered cell
families are in RootCostV2 and the two QuietCell bank modules.
Both QuietCell modules are absent from weights2.283. The
RootCostV2 references to the StepC results are precisely in
the discarded guard proofs of W21.88. Apply this deletion
only to the specialized submission. Verify the assembled
consumer, including any unqualified dependencies, before
removing declarations. Do not apply it to a restoration
of the old seven cases.

The ProductTrades2752 script at 274ff40cd selects numbered
ProductCell and ProductScalar families. Neither prefix covers
these six modules. The WSR283 manifest still lists them at
B113, B200 and B202. No launch saving is assumed.

Run python3 -I -B docs/reduction/scripts/ReaderSmallBank2752.py
with S sizes.tsv, ProductTimes.tsv and weights2.283.tsv in
that order. The three input digests are checked. Output
SHA-256 with LF
c9a784e3a5945c7eef447b6c1a04ac07e453bceae32de73532b28b2e41027151.

Gross 21370 B and 68.34 CPU seconds in the shared PC donor
sum. Use the individually clipped prices max(0,user−3)
plus max(0,sys−6.40), totaling only 12.44 CPU seconds.
Reserve 11370 B for overlapping source passes and 2.44 s
for assembly. Incremental sensitivity −10000 B and −10 CPU
seconds at zero μG. This keeps the other 58.34 seconds in
the model as reserve. In W21.86 do not transfer those
deleted donors' profile ratios to that reserve. Removing
68.34 from the 1167.959739 potential donor total leaves
1099.619739 s even with FullLowDefs. Reprice any further
profile test using the actual retained body and launch count.
