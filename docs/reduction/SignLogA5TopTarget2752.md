# Startup counts and the HT2 target

The two projections needed in addition to Entry.topCall are

    Paid.hasCounts (x : Paid) : LogCap.HasCounts x.v
    Entry.topTarget (entry : Entry x d w .ht2 y u s) (launch : Launch x d w)
      (which : p = baseAt x.p .ht2 ∨ p = chosenAt x.p .ht2)
      (out : HT3.Output p.2.2.2.val (start x.v p y .ht2) t) :
      t.getMem 0x18f0 = s.getMem 0x18f0.

For the first, use Returned.boot as in Paid.savedPath. BootFrame.counts
is on the state before the first scan. CountCell.bounds puts every
count word above the scan packet, so first_mem transfers allCounts
to the exact state given by startup_eq_first.

For the second, set r = x.p.2.2.2.val. Both normalized places have
this same last coordinate. The physical decoded state has
SavedPath.Data x.tree d from launch.hit.saved and the retained scan
path. The normalized decoded state has the same source tree by
Paid.topData. At i = HT3.sibling r 0 use sibling_bounds and both
SavedPath.Data.saved witnesses. Their low and high equations read
the same two source words in x.tree with PC set to 0x1018.
Consequently the two HT3.label values are equal. This is stronger
than the pointer condition Children, which by itself leaves the
two payload limbs unconstrained. Apply HT3.Output.target on each
side, using entry.prior to identify s with w. The words at 0x18f0
are equal because both are the same label reduced modulo 55304.
No assumption about the oracle of the upcoming lower run is used.
