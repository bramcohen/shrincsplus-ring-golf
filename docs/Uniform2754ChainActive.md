# Active rows

The namespace is `Uniform2754.ChainActive`. Use `Uniform2754ChainActiveCheck` for the ordinary contract, `Uniform2754ChainActiveBounds` for packed verification, and `Uniform2754ChainActivePilot` for the detailed endpoint comparison. All work here starts at the physical `ChainBins.Group.activeRow` after quiet labels have been removed.

## Physical data and masks

* The n incoming centers and m=t+l other active labels contribute factors with denominators 16 and 32768 respectively. Every allowed noncenter choice has an even number of copies. `productCost` justifies dividing this count by two exactly. The block's prefix restriction stays in `choices`.
* `activeBill` contracts 13 integer columns per destination. The two indices of `Matrix` are **one-block departures then two-block departures**. The C++ output has these reversed. `ChainCompact.End.matrix` applies that transpose. The number still following is n+m minus both departures.
* Column 0 carries the flat contribution. Columns 1 through 12 carry bins 0 through 11. All share denominator `2048 * radix^(n+m+1) * 16^n * 32768^m`. Only a retained row with nonzero incoming lane uses the shifted lane.
* `rankTransform` proves that each fixed route product can be evaluated using the four-coordinate signed differences and whole ranks from `Uniform2754ChainMask`. `signedEq` removes the eight inclusion-exclusion terms for empty interior boundaries. `totalEq` checks flat plus retained against the unmasked total.
* `Checked size n I M` asks only for those integer identities on the triangle one+two≤size. Use `I = grid u b s P sw sh d` to verify a physical profile. `replay` and `representative` pass checked data into the continuation and the count-grouped bound. `existsOrdinary` and `existsRole` prove existence of matching nonnegative integer matrices with every entry below 2^256 at size ≤ 8. Neither theorem assumes the packed calculation was correct.

## Endpoint synthesis

The one distinguished label x uses `roleGrid u b s P x (role r)`. Helpers at all other positions use ordinary prices. Roles 1, 2, 5 and 6 have slot weights (2,1,1,1), (0,2,1,1), (0,0,4,0) and (0,0,0,4). The witness `weightedMatrix` gives every physical assignment its corresponding slot weight and proves the signed transform has nonnegative entries.

`hotBill` first contracts the entire row. Four times the exact single-H charge is then one of 8p1−p5−p6, 8p2−p6, 4p5+2p6, or 4p6. `pilotHot` compares these signed expressions to the maximum computed using natural subtraction. `pilotWarm` uses role 1 for the single-W row. `pilotPlain` uses the ordinary row in all other nonspiking cases. The pilot lemmas use the already transposed compressed matrices and the two endpoint tables.

The arithmetic remaining outside these modules is to verify the actual compressed integers against `Checked` and the proposed continuation tables. No physical-row identity is inferred from agreement with a numerical model.
