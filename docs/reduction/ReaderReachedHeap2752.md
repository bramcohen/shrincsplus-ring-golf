# Recover matched choices at the reached receipts

W21.158 specializes NonceLowerCallback2752 at 38449f3c4. In
ReturnChoice.Source, replace the matched field of Receipt.PaidCells by

~~~lean
  owner : Stores.OwnerOffer.query l.v = Stores.OwnerOffer.query r.v
  target : l.mid.getMem 0x18f0 = r.mid.getMem 0x18f0
  incoming : ∀ k, Payment.input l.x k = Payment.input r.x k
~~~

Keep the conclusion of paidComparisons. Derive DirectReads on both sides
from the two fits. On SearchPublic queries the direct conjunct gives
right hash equality to the reference followed by the reverse left equality.
Use At.setupBuilder twice with the same packet and bank inclusion.
For each layer take the actual successful Search on each side from callsOf.
Search.commonWon with both launches, Shared.place and the last two fields
gives one I and one G at the two stops. Supply I twice to MatchedChoices.upper.
The first field supplies MatchedChoices.owner. Use these choices for both
RemainingCells and callbacks. No heap or picked pair is an input here.
