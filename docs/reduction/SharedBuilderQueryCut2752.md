# Observe the actual builder by its fixed query count

At a concrete lower-row request state `s`, the native `Builder` witness
from `s` has exactly `N = LowerLeaf.All.blocks l` raw queries. Its
chosen native length `k` is at most `4 + leafSteps l`. The return state
of this builder is open, and no caller setup instructions after it
need to enter the observation. We need a single common-builder
oracle computation on every completion of the stage-start cylinder,
even if the native proof chooses the length for each completion.

For an oracle computation `P`, define `takeQueries N P` by folding it
to a function of the remaining query count. The pure case gives pure
unit. A query with zero remaining count gives pure unit. Otherwise
issue exactly that query and invoke the folded continuation with one
less query. Induction on `P`, using the actual answer to the head
query, proves its raw call list is the first `N` entries of the raw
call list of `P`. The theorem keeps duplicates.

Take `P = execute image CYCLE_LIMIT s`. Each installed lower-layer
witness satisfies `4 + leafSteps l ≤ CYCLE_LIMIT`. The native builder
tape's suffix law at fuel `CYCLE_LIMIT - k` gives the full local raw
call list as the exact builder list followed by some list. Taking
the first `N` queries therefore gives precisely the physical builder
list. This works on every completion with a valid request and does
not require an invariant identifying the first visit to the builder
return PC.

Apply the common-builder fiber theorem to this fixed `takeQueries N P`.
On each fiber fix any representative with a native builder of length
`k`; the representative's exact local computation with fuel `k`
has precisely the same builder call list by the suffix law at zero.
Every member of the fiber agrees on those calls, including the fixed
outside-domain replies. Hence `eval_on_calls` for the local computation
with this *representative* fuel gives the very same open return, state
and compression counter on the entire fiber. The actual ordinary
builder-to-seek setup from that state can therefore be reused.
Equality of independently chosen builder lengths is unnecessary.

All requests of the take-queries computation are common by the actual
builder classification. Thus the refined fiber leaves the subsequent
positively row-labelled coordinates unread. This argument supplies
the setup observation and entry state, while the physical-to-site
identification is still required for the ordinary stage moment.
