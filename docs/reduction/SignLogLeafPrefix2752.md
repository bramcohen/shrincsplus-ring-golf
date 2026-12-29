# Exact stops and calls through the lower leaf routines

## Approach

Use the installed leaf execution with its link set to zero. Reinstall
the real link in the execution states while carrying the stopped
interpreter prefix and the list of HASH calls.

## Estimate

All three bodies and their helpers lie strictly between 0x3000 and
0x6000. The stage stops lie below or above this interval. Even when a
return address is itself a stop, the ordinary instruction that reaches
it starts inside the leaf routine. The operation and block counts are
unchanged by relinking.

## Proof

A successful fetch in the installed execution gives the existing
inside invariant. For an ordinary step apply the relinking theorem to
a singleton step and form both prefixes. For a HASH use the relinked
query witness and its unchanged input. Concatenation adds steps and
appends lists. The resulting execution retains the same group witnesses
as the whole leaf proof, and the trace yields the frame and step bound.

## Entering from the tree request

The four prologue instructions store x1 and x11 before jumping to
the builder. The ordinary successor closure from the three entries
has 113 words, each unchanged. It ends at the first HASH, well before
the modified HT0 offer count at the return site. The prologue stores
are outside the retry frame. The leaf fixed ranges include both control
words. Composing prefixes thus reaches the resume PC with the return
link and tree index in memory and the protected words unchanged.
