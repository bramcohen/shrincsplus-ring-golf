# Independent audit of ReaderPoolLaw §9

**Sound as a conditional reduction.** I checked [§9 at df1d40873b](https://github.com/bramcohen/shrincsplus-ring-golf/blob/df1d40873b/docs/reduction/ReaderPoolLaw2752.md) against the installed definitions. The full application still requires the joint forward law and live-mask stability. Neither follows from the unfiltered ordinary marginal alone.

## Count without an involution on rows

Fix i,j,c. Let T be the full table type, and L(A,h) the stated liveCount. For a given mask A and target y let B be the tables equal to y off A. For any h in B, replacing on A by y gives y and replacing in y by h gives h. The two inequalities stable therefore give L(A,h) = L(A,y). This argument never requires actual live rows for h or y.

The replacement table z gives output y precisely when h belongs to B and z agrees with y on A. Let C be this latter set of tables. The product B × C is in bijection with T. Send (h,z) to overlay A z h. The inverse at v is (overlay A y v, overlay A v y), by splitting each coordinate on A. Consequently the live contribution for this mask is

    card C × ∑ h ∈ B, L(A,h) = card T × L(A,y).

This includes empty and full masks. For a Lean sum, enumerate masks as subsets of D, identifying each with its membership predicate by extensionality. Each live row occurs once. Dead rows output their original physical value and contribute card T copies apiece. Apply allRows at c,y, using the off-mask equality for live_eq. This is exactly the law in SignLogInstalledGridColumn2752. The proof also shows why the row permutation in §4 may move individual original tables. Coin preservation and a change of variable on the entire carrier suffice.

## Off-mask check

SignLogInstalledGridCapacity2752 defines the mask by freeP and fixedTable by the gate's T. On a genuine query use Ordinary.installed_read. The low bytes 2, 1 and 231 distinguish the three forms.

* Salt has low 64 bits exactly 2 and no bits above position 447. The next 128 bits are the candidate and the remaining 256 give saltPayload. The value and block count thus agree with the corresponding salt request. The quotient and remainder by 2^92 recover the 164 and 92 bit pieces of the response.
* For a coefficient the ordinary installation is Fair.fill on the request embedding. At a requested address it returns the corresponding component of scatter raw, elsewhere the background by untouched. A low byte of 1 alone is insufficient for an overwrite.
* For a genuine bottom packet, genuine_kind forces any deep hit to be seed. The top operand is the candidate by candS and the layout. Only zero for the second operand gives the designated seedCell. For nonzero the answers definition reads the background. With no hit the ordinary installation is off the request range. Conversely seed_gen and decode identify every targeted seed address, assuming the source's allSites and form correspondence.

Outside Gen, being off the mask excludes both FreeDeep and FreeGate. The deep hit, gate hit after a deep miss, and two-miss cases in ReaderPlaceFill2752.place_fill_iff give respectively the prescribed deep value, prescribed gate word and background. Ordinary.deep and Ordinary.gates identify the first two with the background as well. These are live-row facts under the specified source and agreement, with no restriction on unused free values.

## Joint law and selector

Fix a supported pair of raw and private tickets. Let R,S,L be the distinct request, seed and salt sites for this column, covered by D, and B their complement. Injectivity uses select, decode followed by projection, and saltPayload. In Uniform2754ImagesFill the table for originalAt fixes R by scatter and leaves exactly the other coordinates uniform. Hence y costs zero for a mismatch on R, otherwise 1/M^(d−|R|) with M = 2^256.

On the forward side the needed hypothesis is uniformity of the **tuple** of background restricted to B, seed words at S and salt words at L at the same tickets. The salt contribution per distinct message is 1/(2^92 × 2^164). Under this hypothesis the probability for a match is 1/M^(|B|+|S|+|L|), exactly the original probability. Uniform background conditional on the seed and salt vectors suffices provided those vectors themselves have the joint product law. Sum by private tape over tickets with their actual multiplicities. The decoder must preserve this joint test, with no eligibility conditioning.

Even that identity cannot replace stable. Take one free-capable site with one row per possible word, all live, constant coins and physical equal to original. Use the full mask only on word zero and the empty mask elsewhere. For the full mask L(A,0) is one and L(A,1) is zero. Unfiltered counts agree, yet resampling loses mass at zero. This is a counterexample to omitting the selector hypothesis, not to §9. For the actual application one sufficient test is an injection, for each A and each pair h,y agreeing off A, from the live rows of coin c, mask A and table h into those with the same coin and mask and table y. Its construction must preserve the actual eligibility and mask after changing the free words. §9 explicitly leaves that test or an equivalent count open.
