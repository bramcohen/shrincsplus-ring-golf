# Carry forward values through a logged column and line

W21.170 after 22846ea16, NonceLowMarks2752 and ReaderLowAudit2752.
Add the Computed.paint field as stated in NonceLowMarks2752.
The signatures of ColumnWay.result and PrefixCells.step stay unchanged.

At the current column rewrite savedCell, use Series.paint with
the initial node supplied by start.parent or start.fresh according
to the guard, and transport the target by target.move. The frame
keeps 4096 and stepRadix equals capRad pointwise by the original
radix argument. At the end of the prefix use prev.guard, prev.test,
the labelPair equality and prev.frame at 4096. Extend SeedPort
back to the start via prev.frame.trans. For an earlier column the
same serial_ne and target.tag_unique proof as in read excludes an
overwrite. Apply the earlier paint at that unchanged cell. Thus
Line.cells retains both the old completed label and each requested
forward value on the original log.
