# Draw coordinates for R2

The old order in R2Lists2752 is an order of signer indices. With the signer's split, Orders.pack is the correct choice. With the reader's split from Uniform2752ReaderDrawSplitLog it needs a change of coordinates. Indeed GiveUp.LogRows.payload is an arbitrary equivalence by cardinality, while payloadWords uses little-endian words. An arbitrary equivalence can exchange zero and one, so the two labels cannot simply be identified by their types.

Let f map reader index i to payload.symm (payloadWords i). This is an injection by read_payload and thus bijective on the same finite type. Let e be its inverse. Then payloadWords (e j) = payload j for every signer index j. In particular

    q_draw l b c (e (Orders.pack p)) = packet l b c (Orders.wire p).

For any Lists object keep short, bound and carry. Postcompose each embedding with e. This preserves injectivity, and the list obtained by enumerating pairs in the new object is the original list mapped by e. Applying readerLists_order shows that these indices encode exactly the old offers, in the same order. For the decoded split the value of the draw projection at e j is Scan.word applied to the cell embedded at e j. Its packet is exactly the one with payload j. This argument is pointwise, so no change of distribution, new randomness or price is involved.

The intended Lean interface is wireLists sp M c h, its order theorem wireLists_order and the pointwise packet identity q_draw_reindex. Use wireLists with decoder.split. Use readerLists directly with the signer split. Neither statement assumes a particular memory representation for an arbitrary equivalence.
