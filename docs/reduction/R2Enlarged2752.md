# R2 with the enlarged physical trees

The same permutation in R2Indicators2752 permits pricing a larger event directly against Rates.loss. This avoids requiring the old-width-only models or a tight count of repeat pairs. Use M : RootModel sp.N V i. Define

    bad z := ¬ (M.rootOf z).Good i ∨ M.ovfOf z

on the nondraw factor. A good root rules out all intermediate repeats and shortages below old capacity. The overflow check here examines the entire raw output of each child, including any unused enlarged suffix. This more conservative flag is usable even when those additional slots are never demanded.

For every coupled pair of arrays, if the root is bad in the first sense, RootModel.old_transfer gives rootOldShortSlot or equality of low 119 bits at a pair from M.allRepPairs. Otherwise RootModel.ovf_transfer sends overflow to slotBucketOvf i M.childSlots. The second implication requires Good, which is available in that branch. This yields a single Coupling to the union of three tape events. There is no conditional probability or requirement that a physically failed raw list be complete.

For the repeat event even the coarse bound #M.allRepPairs ≤ 2^40 suffices, giving 2⁻⁷⁹ by slot_repeatsCap. The bucket cost using the enlarged slots is at most deltaCap i.val. For HT use Orders.Upper k M.rootOldShortSlot and its projection to Fixed.short. Apply Fixed.cover with other = False, then use its draws with JoinTails.any_short_le and its remainder_le. This prices the union of the three events by

    255·1023 / 2^(exponent k + 10) + 2⁻⁸⁷ + 2⁻⁷⁹ + 2⁻⁷⁴.

This is below the main term 2^(-(exponent k - 8)) on all three layers.

For Owner use Orders.Owner 722181 (profile u) M.rootOldShortSlot. Keep the factor 1023 in the numerical bounds of Uniform2754Shortage. At u = 16 the coefficients in units of 1023 / 2^46 are 1, 2, 4, 8·4, summing to 39. At 32 and 64 the coarser bill bounds 17 / 2^36 and 27 / 2^36 already suffice. Thus even at 16 the slack is at least 39 / 2^46, enough for both 2⁻⁷⁹ and 2⁻¹¹¹.

Apply Coupling.bound and the preceding price to the physical bad event on J → Ans. This supplies the bound of Lists directly via active whenever the Nondraw.short flag implies bad. It is also enough to build Lists with short defined to be bad and a supplied injective enumeration of the first offers on its complement. This route uses the same old-join and repeat-pair premises as the existing enlarged models. No change in uG is needed.
