# From partner scans to a complete capped list

Sweep supplies the prefix up to a ready scan and a continuation from its
partner exit. The scan proof itself selects the head of the labelled
chain, proves that its record survives, and returns the selected tail.
Induction on that tail yields the required list of packed offers. A
zero credit ends this induction even if unread records remain.

Dispatch provides one sweep for each new record on either side.
The opposite bucket is the filtered prefix of records already inserted.
Exhausted sides contribute no pairs. With agreement by tag, the two
sweeps give the full truncated discovery order. This proof still needs
the machine callers that reach the scan and route its partner exit.

The check exercises early termination, exact exhaustion, empty lists
and a zero-credit start for every possible bucket length.
