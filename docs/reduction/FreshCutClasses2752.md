# Comparing concrete width fibers and live cuts (RL-02)

Fix sk, top, m, tree0 and mark0 as in SignLogCapMomentCutClass2752,
with the signer sub and the two keyed views. Denote by tr g the
transcript through scan i and by K g the richer kap there. At a
live table g require that the seed address is read through the cut
or by top, or is outside D. Only equality of the seed replies on
equal transcripts at this witness is needed. This is a distinct
obligation from EntryGap, which merely restricts the calls.

Claim: for this g and every g', tr g' = tr g iff K g' = K g.
The reverse implication holds without liveness or seed assumptions:
pointwise the transcript takes the observed answer from obsAt if
present and otherwise takes keyView. Here obsAt uses cutTime, which defaults to zero on
failure, while K records observations through cutT, which defaults
to the fuel. Use cutTime_class, cutTime_le_cutT and obsAt_mono on
kap_obs to recover the first map. The second is kap_key. On the
forward direction only the witness g needs cutTime = cutT. This
follows from Cuts.segment_status and Cuts.status_some at live g.
No such equality is assumed in advance for g'. For the other direction, every call through the cut at g or
by top at g has the same reply on g'. In D this follows by first
reading the option value at g and then using tr equality. Outside
D the extension is fixed. Apply calls_on_calls to top and to the
fixed-length execution through cutT g separately. Both lists of
calls therefore agree, and the option-valued keyView and obsAt at
this same time agree. Apply cutsG_agree using these equalities and
seed equality. At i it gives equality of the cut times, proving
equality of K. The comparison need not hold between dead classes.

For the live class c = tr g take q = q0C (K g), b = b0C (K g),
mk = markC (K g), fs = fsC (K g). Using cut_hconst and cut_hb
with the comparison gives level and fee constancy. Apply cut_hinv
at K g and transport both sides by the same equivalence, which
applies to arbitrary updated tables. Its premises come from scan
coverage, EntryGap and StepGap via hunread_of_gaps, and Tree top
via hkey_of_tree. This supplies the live invariance needed in
FreshLiveFibers2752. The width bound requested is now precisely
the conclusion of hfresh_w_concrete for the original transcript
c with these parameters. Thus the four stage inequalities do not
need to be proved over a refined partition.
