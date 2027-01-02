# Extracting first free queries

For a fixed installed gate G, tree t and labels x take S to be
sched (schema G.Δ).service (N0 G.Δ (N1 G.fams)) t x G.sk
(uses_schema (schema G.Δ)). The history and free set in this
definition must precede the suffix. The background table G.T is
not used in S. Write a packet rule as prescribed, next, recover
and decode from ReaderLinkChronology.

For any Adaptive S define the ask of its Schedule at i and a tape
of Fin answers w to be S.k ((words N).symm w) i. The pre law applies
to an update at j ≥ i, since all entries at k < i project back to
exactly the same BitVec. The distinct law is the required uniqueness.
Transport the packet rule unchanged.

On the service schedule ask at words N d is firstAt of the actual
service Run at i. Indeed gate_disj4 and G.ho imply OtherDisj and
OtherFree by other_disj and other_free. Hence free_none gives
FreeNone. Apply run_eq to remove withTape from the schedule.
In particular a present result supplies an uncached Raw.ask on a
nongenuine free cell. Conversely a state of this form yields that
schedule entry by firstAt.

At a present query q, destS with any background T gives d i by
dest_fresh on S. Thus the Fin response used in Link and Terminal
is exactly the destination answer converted to Fin. This remains
true when T itself comes from the tape-dependent back function.
The schedule and terminal test targets still have to be fixed
independently of the suffix.
