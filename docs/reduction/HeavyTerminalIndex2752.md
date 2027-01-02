# One pass over the H3 terminal layer

Keep the layer and replay loss together. At step t apply the
existing cut to the current layer, advance the kept entries with
the equal rank oracle, and apply the existing growth and rounding
update to the old loss plus the dropped pending-weight sum.
Simultaneous induction gives exactly (reduced t, replayLoss t).

For a terminal state s invert Final.bounds at slots 0 and 1.
Set center to min(lanes,s.center), recent to s.count. At a block
boundary use the prescribed clipped high and the slot as mid.
Otherwise mid is zero and high is floorHigh(s)+slot. In either
case applying slot to a candidate gives back the input index,
including when clipping made the second candidate illegal.
Conversely every fitting profile is its slot's candidate by
bounds, and its slot is less than two. Test compatibility before
crediting each candidate. These two facts exclude both omission
and double counting. Even an off-grid candidate causes no trouble
since only actual joint cells are queried.

Use a natural key pairing (center,recent) and (high,mid) by Nat.pair
and pair those keys. This is injective without any range check.
Insert additions in a natural-keyed tree with zero default. For
every profile the change in its entry on a single state is the
state's weight times its fitting indicator, by the inverse above
and the insert lookup law. Induct over the layer with arbitrary
initial tree. Starting empty and casting entries to rationals
gives retainedCell pointwise. The result replaces a scan for every
cell with at most two additions per terminal state. This does not
reduce the number of states produced at earlier steps.
