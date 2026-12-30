# Physical measure recheck

[Revision 67144e8a09](https://github.com/bramcohen/shrincsplus-ring-golf/blob/67144e8a096810b1eb0d3e6baab2ce9541265cef/docs/reduction/ReaderMeasureProof2752.md) against [the first review](https://github.com/bramcohen/shrincsplus-ring-golf/blob/41c324e78915169723e6d2a2e0ea3a429fcbfbdb/docs/reduction/ReaderMeasureReview2752.md).

**Hold only the conditioning in §5.2 case 3b.** The other substantive corrections pass at paper level under the cited local placement, release and owner invariants. The remaining changes preserve the fee.

## Verdict by item

* **1.1 and inactive owners pass with a notation correction.** The full Coef, Salt, frame and deep image tests exclude the high-buffer counterexamples. Take cls q = clsK (classifyQuery q) throughout lines 41, 57 and 228. The [scheduler](https://github.com/bramcohen/shrincsplus-ring-golf/blob/42b8a3901b/src/Uniform2752ReaderPlaceLayers.lean#L138) takes a PacketKind at clsK. Keep the full header class including unused payloads. Lines 46–49, 161 and 229–231 now align the valid quarter permutation, inactive prescription and malformed cells.
* **2.1 pass.** Saved half links precede hit tests. A miss records quarter links even for hits. Completion flags separate installed entries from partial writes. The projected record keeps first-completion order and saved ancestry. Half zeros keep owner roots and heap operations fixed. Unequal lifts are weighted separately.
* **3 and 4.1–4.2 pass.** The adaptive key addresses are distinct by stage. For a fixed target their replies and hence addresses are forced in order. The three factors of 1/M and the remaining payload factors give exactly the full class mass. Disabled tables are singletons. The source restoration, grouped selector support and live-key restriction now supply the missing tag argument. Use the all-witness partition for CM.
* **4.3 pass.** The seed with second operand zero is distinguished. Matching extra operands stay frozen off the free set. The triangular chain ordering and the fixed exterior extension cover the placement cases. This uses the physical gate word specifications in addition to the independent marginal count.
* **4.4 pass.** Lines 169–171 and 259 restore unused key payloads. The fine context fixes every prescription and leaves the free words and suffix independent. The schedule is a function on possible tapes. For R9 retain ρ in the coarse key at line 252 before summing. It already belongs to the fine key at line 266, so the same proof applies.
* **5.1 and 5.2 M and D₀ pass.** Summation uses conditional atom mass and eligibility before guessed equality. Cached reads and sign grants preserve the induction. Earlier available producers of a hidden label would release it by closure. Seed cells return none. The rates now follow the tested input degree.
* **5.2 case 3a pass with index correction.** The previous step is unavailable and earlier cut fields cannot expose the varied word. Write W = widthL l c. The tested step st+1 is valid only for st+2 < W. The final label is X(c,W−1), and step W−2 produces it. Line 327's X(c,W) is one beyond the endpoint. The stronger inequality already follows from the tested class.

## Case 3b

Line 141 defines u_lay as unpackCoefficients(ρ). Line 334 fixes u_lay while line 342 needs a uniform family of polynomials. Even before any opening, conditioning on that layout fixes the tested value.

For every layout first sum the masses of its raw representatives. This gives the product-uniform coefficient law by [UpperLaw §§1 and 5](Uniform2754WorkerThreeUpperLaw.md). Then fix only the *other* groups and the independent exterior from that law. The varying group is (layer, tree, leaf / 12) across all columns, with g = grpLeaves layer (leaf / 12), including a short final group. The point for a slot is 22·(leaf % 12)+column+1. Use no additional column discriminator in the group key.

The ordered-opening replay in lines 335–341 then works. Any polynomial agreeing with the list reproduces the same chronological observations. There are at most 2g distinct prior points and an unavailable start has a new point. Of F^(2g+1−t) equally weighted coefficient vectors, F^(2g−t) realize any fixed field guess. This gives 1/F, with zero for out-of-field guesses.

## Script

I reran the revised Python checks successfully. The nontrivial weighted tests and adaptive key complement are improvements. The actual cache example uses five words and seven cells, with half 22 reusing a cell. The joint example uses two key stages. Lines 528–532 directly assign val_placeT = val_T for gated and seed queries, so they cannot detect an erroneous prescribed family word. The coarse dictionary on line 556 omits the schedule. The polynomial loop varies coefficients, which models the corrected conditioning. Treat these as finite illustrations.
