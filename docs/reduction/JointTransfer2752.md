# Supplying the ordinary transport premise

For a fixed supported mask history take A,D to be exactly the
active ordinary slots before and after j. In the notation of
Fanout.physical_bill supply its fit hypothesis with A∪D and
the following (m,b,f). Here F is the entering flag at b, and
v the certified list of 36 selection vectors.

| request | m | b | f |
|---|---:|---:|---:|
| ordinary root u | min(u,36) | u/4 | F |
| first | 36 | j/4 | F |
| extra at s | 36 | s/4 | 2⌊F/2⌋+1 |
| guard | 36 | 11 | 4⌊F/4⌋+3 |

Only active ordinary donors are needed. Use exactly one D and O
port per such root and for j<t<36 exactly one port per valid grid
key, shared across monomials. No copies per selected set are
permitted here since sitesOf uses all sites of the root. First
tags belong to j even when unused. For invalid small tags assign
the dummy role first j of age zero and coordinate zero. Late roots
need no port embedding in this proof.

**Timing.** For every t in A∪D with s−t in lags, a guard has
s=44 and s−t≥9, otherwise s≤45 and s−t≥10. Hence t≤35 in
either case. At an ordinary destination s≤u+9 gives t<u.
Likewise first destinations have s≤j+9, hence t<j. Thus t<m.
There is no demand that the donor's block be strictly earlier.
For example t=8,u=9,s=18 is an admissible timing with both roots
in block 2. Its donor is read directly from the prefix list.

**Flags.** Put y(d) = sideBit x d ≠ 0. Then flag equals rolling y
by recursion. In a contributing block d=t/4≤8 the unresolved
mask has a set bit for t≠j and hence differs from quiet, whether
or not the free slot also remains set. By rolling_bit this gives
enabled b F t whenever d<b and b−d≤3. Other lags have no flag test.
At an extra, t≤s−10 implies d≤b−2, so setting the low bit cannot
change the test. At the guard d≤8, hence b−d≥3 and only bit two
can matter. This justifies the reduced lookups in finish. Neither
changes the flag carried in the trace. The last two blocks insert
zero as specified in sideBit.

**Price.** Send D,O to the two Boolean ports and each early key
to its own right port. These maps are injective on sitesOf t by
construction. Represents follows from the role definitions and
the marker position formula of Target.site. Take ordinary donors
from the per-slot vector for the actual entering flag, divided by
K.alpha. Cert.covers bounds them by the componentwise maximum
at t. Thus active_lag supplies exactly the pricesAt bounds, even
in a same-block case. Cert.incoming_size supplies fullRows. Use
Family.realizes, the recorded guard offset in [512,1537] when
applicable and Cert.no_early_marker for Ready. With Certified
transport tables this proves

    L.transport (A∪D) L.donor y ≤
      fast (I.tables z) z (incoming (v.take m) s b f z) / K.alpha

by fast_transport, without using a first donor. This is the
premise of live_budget. For first sites the j+10 cutoff excludes
the direct fee automatically.

A positive run-exit surcharge has divergence turn s−11 or, for
guards, possibly s−10. At a guard the two turns 33 and 34 both
belong to block 8. At other sites a turn in block zero occurs
exactly on dates 11 through 14. Use exit_allowance once with the
actual exit label sets, since at a prefix each label contributes
only its latest exit. A separate exit at j+2+z can cost one
unit at lag 10, offset 12+z, within exitUnit. Its guard lag is
at least ten since j≤27 and z≤5. These deductions assume the
single-transition estimates in InteriorHistory §2.

Run python3 -I -B docs/reduction/scripts/JointTransfer2752.py.
The SHA256 covers stdout. The symbolic audit checks 15360
flag bits, 7236 active-mask and 162 quiet-mask/free combinations,
75197 donor timing pairs including 1491 same-block pairs, 8341
run-exit timings and 1781 possible lag-ten separate exits. It
uses a superset of the supported timings. It checks no numerical
table certificate or Lean build.
