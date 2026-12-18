# Local table conditioning in E1, E2 and E5

The local failure set is computed from the local table. Drawing a second uniform table after fixing the set changes the law. The following paper argument moves that conditioning through the local comparison. It identifies where the existing unconditional interfaces have to change.

## Fix only the exterior first

Separate the local table U from the exterior x. At precisely the one-block positions satisfying [LocalKey](../src/Uniform2754TransportIndependent.lean), [overlay](Uniform2754FinalChart21.lean) takes its answer from U. All other queries use the exterior. With independent uniform inputs this has the original law, because the one-block addresses are determined uniquely by their 512-bit payloads. Unused entries in either component integrate to one. Apply packet installation on the disjoint addresses. On occupied positions [rawPatched](Uniform2754FinalFlagVisit21.lean) gives the unchanged local value.

For fixed x let F(U) be the streamed failure vector. The actual outer key is (x,f) with mass proportional to the number of U with F(U)=f. Its lower law uses a uniform U on that fiber. Equivalently, sample x and U first, then export (x,F(U)). The recovery identity follows by summing the fibers. The fresh variables described in [the exposure argument](Uniform2754ChainExposure.md) must be independent of this indicator or averaged before the split. In particular the genuine upper leaves must enter F only through their released values.

## Pay inside each fiber

Fix a supported f. Write P(U) for F(U)=f. Construct the network and all estimates using this fixed f. For each exterior draw and each fixed start and digest draw, let M denote its mask on the local comparisons. Require that in every nonempty chunk(M,R,k) membership of the owner of i in k is precisely success at i. The [flagVisit identity](Uniform2754FinalFlagVisit21.lean) holds for any two answers and any top table. This allows one fixed reference answer in F independently of the current draw. The outstanding concrete check is to connect that visit to the network mask for all i. Once it holds, [classConstant](Uniform2754FinalMask21.lean) makes P constant on every comparison chunk.

Use [classPrice](Uniform2754FinalClassPrice21.lean) on the unconditional local table with predicate P. The only chunks requiring a comparison witness are those meeting P. With pay the retained physical indicator, main the invoice and side the ancillary charge, the conclusion is

    E_U[1_P pay] ≤ E_U[1_P main] + E_U[1_P side].

Divide by Pr(P) only for a nonempty fiber. This gives the inequality under the true conditional law with coefficient one. In particular no reciprocal rare-event multiplier is applied to either invoice. The argument also works when each fixed start and digest has its own partition, since P itself is fixed. Dropping the indicators on the right before this division is generally invalid.

## Subsequent averaging

The [line cost proof](../src/Uniform2754TransportBottomDriverOuterMeterLines.lean) ends by applying reader_bound separately for each exterior state and U. Its table averaging can therefore use the conditional law if the network at that U is chosen before the starts, digest and fair tape and the corresponding safety, decoder, quiet and invoice premises hold. Swap the U average with starts and digest only when their law, fixed by the public key and exterior state, is common across the fiber. Keep the U-dependent engine intact. Average the resulting lines over the actual conditional table law and the same fair tape. The auxiliary local variable may be carried as part of the coin space in the abstract comparison. Side charges likewise need either a pointwise bound or an estimate under this very same conditional law.

There are two independent numerical averages in play. The price of the resulting mask uses the seven unconditional joint inequalities from the original draw. The conditional invoice bound above is applied at each mask, and multiplying back by the original mask masses recovers those unconditional prices. A zero-mass fiber needs no arbitrary denominator.

## Implementation boundary

The existing [Family.pays](../src/Uniform2754TransportBottomDriverOuterMeterFamilyCost.lean) performs a uniform table mean. A conditional version should use the preceding indicator inequality before the final reader average. The [slice interface](../src/Uniform2754TransportBottomDriverOuterSliceIndex.lean) already has the relevant dependent coin law. Verify its actual support agrees with the chosen fiber before reusing it. The [rawAverage](../src/Uniform2754TransportBottomDriverOuterPhysicalRaw.lean) in the old physical evidence also uses a uniform table. Replace it by the fiber average on both sides of the retained comparison. Merely supplying the new key to either old unconditional interface is insufficient.

[Resolver.Consistent](../src/Uniform2754TransportBottomDriverResolver.lean) currently requires all one-block responses to agree with U. For the separated representation restrict that premise to LocalKey, or reconstruct a completed table whose other fields come from the exterior, keeping their conditional law explicit. Check stored_eq, agrees, reply, answered and on_menu at the restricted sites. The latter choice requires a fresh audit of every conditional averaging step that reads completed entries. The restricted premise is preferable.

The proof still needs the actual owner equivalence, the service comparison on active chunks, the remaining side charges and the start and digest factorization. It does not rely on any numerical margin.
