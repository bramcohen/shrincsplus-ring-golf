# Recovering the active writer from a recorded offer

Use the namespace of ReaderActiveWriter2752, abbreviated here to
VerifierRelease. Fix d : Decoded h m and S : StepsAt P xs y. Write
z = tailEntry sk m and key = packetKey h roots. We use the comparison

```lean
OfferLiterals sk roots d S :=
  ∀ s u row (f : Offer s u (profileIndex d.digest) row h (saltOf d)),
    Arrived (tailEntry sk m) h u →
    Producer (a := d.digest) f (packetKey h roots) →
    ∀ path, Tail (profileIndex d.digest) row
      (observed (profileIndex d.digest) row s) u path →
        Literals S d.fields (f.ok.head.attach path)
```

The producer gives the four verifier cuts on every such path.
The comparison of actual fields to d remains a hypothesis for the
reader integration. No payload equality follows from a salt alone.

## Matching the digest

```lean
theorem physicalOfOffer (hi : i < 2^25)
    (hit : Recorded.AtOffer sk m h roots buf i)
    (eq : saltAt (tailEntry sk m) h i = saltOf d)
    (cmp : OfferLiterals sk roots d S) :
    Physical sk d S (some buf)
```

In hit take the accepted digest a and the offer f from s to u. The
loaded message and Loop.nonce_index at n = 2^25 - 1 - i give

    msg (saltAt z h i) m = SaltWire.index z h i.

The bound is needed here. For i = 2^25, truncated subtraction gives
n = 0 and the round trip returns 2^25 - 1. On a live ticket the
identity holds. Replace the salt by saltOf d and use d.reply.
Then a.val = answer z h i = d.digest.val, so subtype extensionality
identifies the accepted digests, including the dependent profile.
Substitute a and transport the offer together with its producer along
the salt equality. This is a single existential over the offer, with
its producer as a dependent conjunct. Applying cmp to it and the
arrival from hit proves Physical. The option is present by construction.

## Two ways of supplying the salt

Both theorems take the same installed result and comparison

```lean
(out : evalWithAnswerFn h (machinePrograms sub .sign (sk,m)) = some buf)
(cmp : ∀ roots, evalWithAnswerFn h (root scanFull sk) = some roots →
  OfferLiterals sk roots d S)
```

and conclude `Physical sk d S (some buf)`.

* physicalOfSalt takes `wire.salt buf = saltOf d`. From
  Recorded.receiptOfResult out take the successful top pair, the live
  bound, the AtOffer and the stamped salt. Combining the last equality
  with the supplied one gives the equality for physicalOfOffer.
* physicalOfResult takes `chosen D r H m = some (saltOf d)` and
  `InstalledPrefix sk m h D r H`. The latter means that for every
  successful top pair and every active trace ending at a selected,
  successful visit p at i, there is a retention map K with K p true,
  either exclusion safety or LocalSuccess, and Agrees through i. Allow
  the map to depend on the observed prefix. Use the opening conclusion
  of the receipt at this K. By definition, opening binds chosen and
  maps the digest cell at its salt. After rewriting chosen, an empty
  cell contradicts the returned pair. For a present cell, projecting
  the salt from equality of pairs gives the required equality. Apply
  physicalOfOffer on the very same receipt. This route needs no
  separate assumption that the cell at the chosen salt is present.

For use with Physical.writer, rewrite the actual signed response with
out. Neither route assumes that the reader generated the offer or
that an arbitrary retained place produced a matching signature.
