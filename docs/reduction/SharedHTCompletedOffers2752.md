# Complete the priced root offers without changing the data catalogue

Fix the layer, the loaded place, and the nondraw word array. Let (K)
be a duplicate-free list of priced root keys in their prescribed
discovery order. In the ordinary case it is the slot model's root
order truncated at the priced offer limit. The ordinary-good
hypothesis gives distinctness by `Root.unique`.

For a root key (x), write (operatorname{offer}(x)) for
`OfferClass.packet` at the fixed row, leaf digit and upper digits,
with the payload of (x). Its evaluation is the existing
`InstalledRows.replies` at that key. This packet map is injective
by `packet_inj` and injectivity of `payload`. Therefore the
constant slot schedule that emits (operatorname{offer}(K[t]))
at each (t<|K|) is fresh. Completing this schedule against a
fallback hash gives exactly the assigned offer word at each key.

Every offer packet has low byte 4 in word zero. This follows by
reading word zero of the one-block packet. Even without an upper
bound on the fields, the enclosing reduction modulo (2^{64})
does not change that low byte. In contrast, each nondraw atom has
low byte 0 in word zero by `Atom.fields`. Read word zero with
`Atom.read` and the low-word equality in `Atom.parts`. Therefore
no packet in the scheduled data completion is an offer packet.

Use the offer completion as the fallback of `upperCompletedHash`.
The outer data completion leaves every prescribed offer packet to
its fallback, and the inner offer completion returns its assigned
word. Independently, `upperCompleted_catalogue` applies to that
same hash, because the slot-model equality holds for any fallback.
This gives one completed hash with the exact data catalogue and
priced offer answer list. The offer completion does not require an
assignment for keys outside its priced list.

The proof produces equality at each list index, hence equality of
the entire answer list in offer order by list extensionality. The
local consumed-packet theorem still has to identify the physical
offer ordinal with that root key before transporting the answer via
the exchange.
