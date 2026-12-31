# Head agreement on produced receipts

Use the changed selector and returnSource at one ordinary member.
Assume the external physical hypotheses in ReaderPhysicalAssembly
at a8a7db619, including the fitted and upper projections of the
same source. For all uses of the builder, top and row calculations
below retain their actual launch and bank hypotheses. This assembles
the conditional comparison of 5.7.4. It makes no claim of a joint
population realizing these inputs.

In the opens and namespace of Uniform2752NonceReturnBytes, use
Traced and tracedOf of NonceLowerReceipt2752. The precise interface
to prove for this source under the stated hypotheses is

~~~lean
def ProducedAgreement (s : Source V) (D : Finset Query) :=
  ∀ (w v : Trial Empty), s.Fits D w → s.Fits D v →
    ∀ m n z y, evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z →
      w.kept (w.place m z) → evalWithAnswerFn v.h (programs .sign (v.sk,n)) = some y →
      v.kept (v.place n y) → ∀ q, q = issuedKey w m z → q = issuedKey v n y →
      ∀ l r : Receipt, l.At s w m q z → r.At s v n q y →
        Traced l → Traced r → l.Shared r → l.Fields r
~~~

Fix the witnesses. At.sk and At.hash let the two instances of Fits
supply eligibility at their actual paid records. At.place and kept
give activity at the common place. The three lower comparisons use
the Traced searches for these same priors. In order ht2, ht1, ht0,
start at zero and then use the preceding common target given by
NonceUpperAcross. Keep the pairs used in each prior using pickTwo,
pickOne and pickZero as in NonceLowerReceipt. We can now construct
Receipt.Fields in declaration order.

1. Split savedSlot into its five disjuncts. Apply NonceLowMarks
   at 1 and on [4,48), then NonceUpperMarks on [69,91), [91,112)
   and [112,134). These comparisons are at the two receipt states.
2. For left and right use NonceOwnerMenu at f6c10d262. For bank
   use NonceOwnerBank at ed82815fe with the winning callback answer.
3. For nonce split the four indices in the definition of nonces.
   Use NonceTopAudit for the top and the three nonce equations from
   NonceLowerCallback on the picked pairs for the lower terms.
4. The ring field is the last result of NonceOwnerMenu. For leaf
   repeat the four-index split on labels. Use the corresponding
   label equations, applying congruence of division by newCT at
   the given index. These projections are the arguments of collect
   in Retained.reads.
5. At i take earlier.source_at on the left and apply Retained.source.
   Split the source proof by Earlier.Source. For top use the same
   q on the right, for lower the same layer and q, and for owner
   the same q. The bound and slot equality transport by Shared.place.
   Construct the right disjunct with its own node and reflexive node
   equality. Thus no inversion of slot or uniqueness of a representing
   source is required. Apply the right Retained.source. For top the
   raw pair equality is the sibling comparison of NonceTopAudit.
   For lower use the picked pairs at count−(q+1)+1 as in
   NonceLowerCallback. Apply congruence of HT3.value to those raw
   pairs. For owner use the last paragraph of NonceOwnerMenu
   directly at the common slot. This proves all 36 raw equalities.

To obtain BytesAgree open its two returns, apply tracedOf on the two
output equations, and rewrite the At tickets by the two given key
equalities. Apply At.shared and ProducedAgreement to these witnesses.
Receipt.Shared.sameBytes with the two At.bytes equations concludes.
Use this proof in place of bytesOfHeads at returnsOfShots. The Salts
argument still uses the ordinary receipt projection and ShotTransfer
from Assembly. No premise on arbitrary untraced heads is needed.
