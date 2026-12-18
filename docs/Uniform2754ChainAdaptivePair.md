# E4 · Predicting the second endpoint later

The second prediction may depend on the first answer and on intervening answers. There is no extra debit for this delay under the conditions below. This is a paper argument for the existing [Double interface](../src/Uniform2754TransportBottomDriverOuterPhysicalPair.lean). No change to the common tape law or the other six marks is required.

## Fixed slots

Fix a mark l and slots a < j. Write P and R for two natural-number predictions on a run. Require P to agree on [same a](../src/Uniform2754TransportBottomDriverOuterPhysicalTape.lean) and R to agree on same j. A positive charge, bounded above by one, must imply that the endpoint at a equals P and the endpoint at j equals R. This weakens the earlier common-prefix requirement in [pairMark](Uniform2754FinalPrefixMarks21.lean).

For every value y choose a permutation Sᵧ of the answer alphabet with the property

    endpoint(Sᵧ(v)) = y  →  endpoint(v) = 0.

Here is a concrete involution for the [actual endpoint](../src/Uniform2754TransportBottomDriverOuterPhysicalEndpoint.lean). Write each answer as the tuple of its bottom 121 bits, the next seven bits, the quotient and remainder on dividing the next 64 bits by 131, and the last 64 bits. Keep the seven bits, quotient and last 64 bits unchanged. At each quotient swap the pair (bottom, remainder) encoding zero with the one encoding y if the latter exists there. Otherwise do nothing. Zero is available at every occupied quotient. The swap fixes all other pairs and also works when y is zero or outside the range. Thus no equal-fiber assumption is needed.

In Double take r(w,u) to overwrite a by u. Take b(w,v) to overwrite j by Sᵣ(v), where the subscript is the prediction R(w) computed on the input to b. For fixed w, averaging over v is unchanged by permutation. Hence b is fresh by the ordinary uniform overwrite lemma. This argument treats the entire test function, including any dependence on future slots.

For each original w use the two constants P(w) and zero in Double. A hit after b(r(w,u),v) forces endpoint(u)=P(w) by prefix agreement at a. The prediction at j is R(r(w,u)), since overwriting j preserves its strict prefix. Thus the involution forces endpoint(v)=0. Apply pair_price unchanged. The existing total and the seven-mark accounting are unaffected.

## Scope

The earlier index must still be fixed for this mark, or selected by a proven measure-preserving rule. Choosing among many earlier answers after observing them does not satisfy this proof. The two predictions must be available strictly before their respective slots. A predicted value may be completed arbitrarily on impossible prefixes so long as it remains constant on the required fibers. For a concrete application still supply the trace, ownership and hit implications. This argument does not construct the global tape rearrangement or the retained comparison in E5.

The [finite check](Uniform2754ChainAdaptivePair.py) tests the unequal last quotient, invalid predictions and a prediction depending on an earlier answer. The algebra above applies to all bit widths.
