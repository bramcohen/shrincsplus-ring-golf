# A common finite domain for the scan indices (CERT.3.2.ASM)

The all-index premise hD of cut_hinv and hfresh_installed is not
itself a statement that a particular scan is executed. The signer
footprint is only a bound on executed calls. Avoid requiring a proof
that every possible scan index occurs.

For each key sk enlarge a base domain D by the union over m of
the image of SaltWire.message (zM sk m) on all salts. Call the
result scanDomain sk D. It is finite since Message and Salt are
finite. For every i : ℕ and every g on this enlarged domain,
scanQuery sub sk i (m,g) belongs to this added union by
index_mem_message at entryOf sub sk (m,g), definitionally zM sk m.
No bound on i, liveness condition or realization argument is needed.
In particular wrapping indices on dead tables is harmless.

Use the domain parameter of certificate_price, with the base being
certificate_domain or the union of any key and all sign footprints.
Both covers pass by inclusion. Supply the resulting all-index proof
to hfresh_installed and to cut_hinv with the same tables. Entry,
step, seed and stage premises, as well as setup and replay, must
be supplied on the enlarged domain. This is a choice before forming
the trace and does not transfer a fixed trace or prove the old
domain contained every scan. The installed price conclusion is
domain independent.

Use top = Top.root Top.scanFull sk and the keyed tree0 and mark0 on
the chosen tables. Set t m = FreshCut.actual at this top. The frozen
component of StageLaws for t m follows by applying frozen_of_segments
to Sample D at (m,g). The quote uses only the fee and live status
there, so restricting to m changes neither side. Do not commute a
recursive segment calculation past the restriction. For ht0, ht1 and
OwnerCost apply the three sheetInner lemmas to the message trace
projections. Use the given skip bound and hfresh_installed for ht2.
Apply sign_price_of_msg_traces with KeygenTie.path_of_tie_at,
tie_fits and moment_2752 as in certificate_price. This proves

    (𝔼 m, images2752.signPrice sk m) ≤ (2 : ℝ)^16

conditional on SetupTrace, skip, Replay, live call gaps and seed
visibility and the scan, stop and four stage data on these tables.
It has no hD premise and no arbitrary fresh bound premise.
