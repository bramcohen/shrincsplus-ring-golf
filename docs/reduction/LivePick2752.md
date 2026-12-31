# Use the live channel selector in the extended meter

With both old and new imports in the namespace and opens of
Uniform2752FinalPExtMeterBound, the comparison is

```lean
example {sz : Sizes} {K : Type} {n : ℕ}
    (U : Tape (n + 1) → Channel sz (K × Coord)) (z : Answer) :
    Meter.pick U z = _root_.Uniform2754.Compiler.Tape.pick U z := rfl
```

Each side reduces to `U (put z (fun _ => 0))`. In particular U is
unchanged. There is no appeal to independence of the tail or to
agreement of distinct channels. In issueNextE both the release update
and the payload use this one channel. Thus the visible value computed
after the release update also agrees by reduction. In otherNextE and
digestNextE keep the cached reply if present. The fallback field
(other or fiber respectively) on either selector is definitionally
the same, also for an absent digest result. In the three corresponding
bound proofs unfold the live selector where the old selector was
unfolded. The existing Timed hypotheses justify replacing the suffix
as before. No change to the policy, saved ticks, marks or reserve.

In BaseB replace the import of OuterMeterPosted by LiveDigest.
In Bound replace OuterMeterBound by LiveDigest. Use the full name of
the live selector to avoid ambiguity. The comparison above is a
paper check with both definitions visible. Keeping the old import to
state it in the new module would defeat the split. Preserve all three
definition signatures and all original theorem statements.

Run `python3 -I -B docs/reduction/scripts/LivePick2752.py DIR REPORT`
on the OutsideLedger inputs. Four lines have SHA256
`3c85d2e9865a881060712f5c3d9ca1a011a3669cb5ea1f46dfe76829ea396c82`.
The Bound edit alone removes nothing. Both edits together disconnect
110 modules and 209880 reduction bytes after the earlier cuts for the
same 200 roots. Charge the clients and retain any dependencies still
required elsewhere. No μG or time change.
