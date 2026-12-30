# From a priced top call to the capped image cover

## Approach

Use a fixed-segment top price for each hash and the existing proof of
paid progress after startup. The postcondition of the price may depend
on the hash. Only its return PC matters. In particular a TopBack witness
does not have to name the abstract root pair in advance.

## Estimate

A live path to the first return has length at most the sum of the two
price components. Here 609,051 + 4,408,522,852 = 4,409,131,903. The top
allowance is 4,416,094,483, leaving 6,962,580 steps. The remaining
55,517 startup steps are accounted for in SignLogIndexedBootProof2752.md.

## Proof

Fix a hash and a successful root evaluation. Obtain the priced segment
and the proof that its endpoints have PC 0x1010. Apply returned_of_price
to these and the evaluation. Its path uses topCut, which has the same
two PC equalities in the same order as CapBootRange.either. The Front
interval contains the entire BootSpan. The resulting Returned witness
includes a path and trace for this very hash and pair.

Feed these witnesses to BootProof.paths together with the paid progress
hypothesis. The resulting BootPaths yields CapActualCover by actualCover.
For the special case of a top price ending in TopBack, eliminate the
existential tree and mark only after fixing the hash, and use TopBack.pc.
The success data comes from the heap path. No identification of the
postcondition's tree with the heap witness is required.

## Elaboration cost

Two applications of existing proofs and two existential eliminations
suffice. The price, paid progress and cover remain opaque during the
composition. There is no evaluation of the image or enumeration of hashes.
