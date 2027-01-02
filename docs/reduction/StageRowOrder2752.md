# CERT.3.2.6.C — one installed lower row and its remaining discovery strip

For a half-step with current partner cursor c and
end e, the untested matching ranks are the increasing
range [c,e) filtered by equality with the drawn
label. The nonroot logical row calls firstHit on
the shifted test p(c+j), for j<e−c.

If firstHit is none, its specification says all
entries of that range are rejected, so the filtered
list is empty and rowNext advances STEP. If it returns
i, its specification says all ranks c through c+i−1
are rejected and c+i is accepted. Split the range
before that rank, filter the three parts, and obtain
the singleton head c+i followed by the filtered
suffix beginning at c+i+1. The installed matched
successor saves the pointer for that exact next
partner rank. The capacity bound and curIdx_eq turn
the saved 32-bit pointer back into the natural rank.
The new cursor gives the remaining filtered list
directly, including the empty suffix after a last hit.

At a half-step s, the drawn rank is s/2. When s is
even, the partner rank is strictly smaller than the
drawn left rank. When s is odd, the partner rank is
at most the drawn right rank. Thus from the emitted
ordered pair (li,ri) one recovers the half-step as
2li if ri<li and 2ri+1 otherwise. This uses the
partner-range bound, including the tie in the right
draw. A pair cannot be repeated by a later hit of
the same strip because the installed cursor has
already advanced past it. A different half-step
cannot emit that same pair because its half-step is
recovered from the pair.

The lemma here identifies the nonroot row outcome
and saved suffix. Lifting it through a whole search
still needs preservation of each inactive frame's
cursor and STEP, and the identification of the
observed tag prefixes with the priced tape values.
The root uses its existing tagged-chain order and
link cursor instead of the contiguous partner cursor.
Its separate continuation lemma must preserve the
untested suffix through the judge callback.
