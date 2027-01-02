# Replay first physical requests in the ordinal exchange

Fix a refined cylinder on coordinates `S ⊆ D`, with fixed values `v`,
and an installed continuation program `P` from its fixed starting state.
This argument turns a causal site decoder for `P` into the `ask` interface
of the ordinal exchange. The site decoder takes the known-answer table
and the next physical query. It must return the site used by the actual
continuation. Establishing that identification for the installed search,
and bounding repeated site labels, are separate obligations.

Initialize a partial answer table with `v` on `S`, zero outside `D`, and
no entries at the free coordinates. For any assignment `z` on the
complement `Unread S`, this table agrees with the actual hash of
`mergeCyl S v z` wherever it is defined. An update with the actual answer
preserves agreement. The first unread query returned by `nextUnread`
cannot be outside `D` or in `S`, since both classes already have answers
and updates never erase entries.

From a list of previously supplied responses, recover the known table
by replaying `nextUnread` from the initial table. For each response, put
it at the first currently unread query. Replay fails if it receives a
response after the program has no unread query. Define `ask` on an
answer list by that replay, a further `nextUnread`, and one application
of the site decoder. Give its query component the type `Unread S`.
Thus `ask` can be evaluated from the responses alone.

Use an actual trace witness whose successive entries are pairs `(q, site)`.
At each extension, the next query and site agree with `nextUnread` and the
decoder of the current table, and the table learns the actual answer `z(q)`.
Induction on the witness shows that replaying its answer list restores its
current table. Every query already in the trace has a defined answer in
that table. The next pair therefore has a new query, even if the raw
physical program has repeated a known query before it. If the site is
also new at each extension, the same induction yields `RequestPrefix`.
The ordinal exchange then gives the actual response to every visited
site, at any horizon at least the witnessed trace length. The raw tape
continues to charge repeat requests independently of this exchange.
