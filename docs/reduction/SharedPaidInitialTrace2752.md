# Exact initial trace of a selected paid scan

Take a `ScanAt` witness and a selected physical place `p` for its actual
scan reply. `selectPhys_some` identifies the same `Digest.pick` and shows
that it is eligible. Run `LogCap.route` from the post-hash state. Since the
place is picked, the route reaches the history dispatch. Its no-selection
alternative contradicts the chosen `selectPhys` result. Its paid
alternative supplies the ordinary steps and `Paying` at `p`.

`launch_with_decode` starts at that same `Paying` state. Its decode and
HT3 handoff are ordinary `Steps`, and they finish at the HT2 request with
the count tables. Concatenating the route, history dispatch, decode, and
handoff yields an empty timed request list from the post-hash state to the
actual HT2 request. The earlier `LogCap.call` supplies a twelve-instruction
ordinary prefix and exactly one scan query. Appending it therefore gives
an exact singleton trace from the scan to the HT2 request.

For application to a concrete shared cut, take `fsAt_scanAt` at its live
level. A shared `kindAt` implies `PhysSelect.kind` is non-skip. The skip
equivalence `SignerLog.History.kind_skip` therefore excludes `selectPhys =
none` and yields the required selected place. The fixed-hash witness uses
this exact history and actual scan reply, so no other choice of history is
needed.
