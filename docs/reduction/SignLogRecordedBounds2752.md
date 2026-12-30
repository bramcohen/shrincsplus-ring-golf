# Index bounds along the recorded scan

The statements of `Trace.account`, `Trace.paymentOrder`, `follow`,
`salt_eq_ticket` and `ticketQuery` stay unchanged.

Write D for 2^21 and N for 16D = 2^25. A live pair satisfies j < 15
and i + D j < N. Every componentwise predecessor is live by monotonicity
of multiplication by D and addition. Use this for both the skip and the
retry step. Charge the step to the remaining fuel by the identity
(i+1)+f = i+(f+1). Thus the recurrence can be applied with one extra
unit of fuel at the predecessor.

At any live pair, i ≤ i + D j < N. This contradicts i + 0 = N at the
zero case of the scan. It also gives i+1 ≤ N, so i + ((N-(i+1))+1)
equals (i+1) + (N-(i+1)) = N. This is the initial fuel identity for the
payment order at the winning call.

The remaining nonce counter N-(i+1) equals N-1-i by commutativity and
iterated truncated subtraction. This is at most N-1 < N. Converting back
gives N-((N-1-i)+1) = (N-1)-(N-1-i) = i because i ≤ N-1.

A standalone test using named definitions for D, N and the payment
limit reproduced three failures of arithmetic automation. The direct
proofs use monotonicity and definitional equality at the two limits.
