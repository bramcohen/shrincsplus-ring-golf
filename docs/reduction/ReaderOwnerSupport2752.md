# Lift observed ranks from one reference

W21.189 at 122a9ad60 follows the first section of NonceOwnerBank2752.
At one place p use a fixed reading B and a single vector L.
Keep the following premises for each paid record x with actual
offer states v,i and snapshot r satisfying r.AtOffer x v i.

* B is realized and has Returns j for some ModelRun x j.
* At every present rank of B and every degree the coordinate
  of PaidVector p x equals the corresponding coordinate of L p.

AtOffer.run gives ForPaid x and the rest of AtOffer gives
Shot x (x.sk,x.h,r). Use ForPaid.peer at its own place to get
r.Returns k for a ModelRun x k. By ModelRun.unique j = k.
Apply Vectors.controlOfReturn to obtain SameControl B (x.sk,x.h,r).
The first projection transports each present rank of r to B,
so the coordinate equations hold on r. Keep the second projection
to compare picks of two receipts via B.

For a pair of such receipts, use the reference equations directly
at each transported rank to equate their two vectors. This and
the pick comparison supply the two support inputs of ownerCells.
Use Mixed.join with a common right seek and queryOfTree for the
remaining inputs. No equality of unobserved coordinates is needed.
