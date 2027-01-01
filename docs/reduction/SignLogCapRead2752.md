# Transport of owner path reads

Estimate the largest accessed offset before alignment. An entry supplies
the packed links at offsets 16 and 20, and the sibling limbs at 0 and 8.
A menu record supplies the second links at 48 and 52, its three payload
limbs at 24, 32 and 40, and the nonce at 48. Their aligned addresses
stay within the respective 32 and 56 byte bounds. Both selectors read
low metadata words. All 21 times 54 marks fit in the fixed high region.

Use the linked path in the initial state to prove equality of every
physical cell read by the descent. The menu equality then identifies both
opening siblings and the nonce. The auxiliary ReadCells witness uses a
dummy answer solely for the selector and nonce lemmas. The final choices
proof quantifies over every possible digit, independently of the answer.
