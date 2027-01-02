# The ordinary option at low-byte zero and four queries

The comparison here is of the ordinary rule option before its
tape fallback, for the exact compiled direct rows. This supplies
the zero and four parts of R.12.2.u4. Fix a query q with low
byte zero or four and a common ordinary history es.

First compute the rule of any installed Menu d at these headers.
The header excludes both deepAt and Form by shape_disj, as well
as the quarter and middle decoders.

* If q.1 ≠ 0 then neither recorded nor upper can decode it.
  For recorded, use mem_recorded and recorded_one. For upper
  use mem_upper and UpperSet.header. Now gate_none_low and
  gateOther give some (h q).
* If q.1 = 0 and cls q = none, use DirectGate.Fixed d.
  In the recorded branch the actual family returns some (h q)
  since d.recorded q. In the upper branch its chain test is
  false, so UData.ans uses d.fixed q and again returns
  some (h q). If neither family decodes it, gateOther returns
  some (h q). Use d.disjoint and gateAt_of_decode to justify
  which family supplies the answer in either decoded branch.
* If cls q = some level, this is a chain query and belongs to
  the actual upper cells. Use mem_upper and the left branch
  of UpperSet.mem. Disjointness fixes upper as the selected
  family. In UData.ans the chain branch returns some (h q)
  exactly when d.upperRelease es q = true and q = d.chainPacket q;
  otherwise it returns none. This argument checks presence,
  including failure of the physical test.

For two installed members t and u with the same selected tag,
assume the ordinary hash equality off message coordinates,
the common raw table, and the equality of d.release t es and
d.release u es. The first two facts are provided by W21's
seededPaidTag_same_words. The release fact is available if the
installed upper release is the raw/coin factor: the coins of
the same selected tag are equal by original alignment.

Every q here is off msgCoordinates by msg_low. Thus the two
hashes agree at q. The same reasoning on every classified
query, using Physical.class_cell, proves equality of the
two mixed functions. On a nonclassified query mixed uses only
raw. For the compiled direct rows the chainPacket is
(UpperWalk.undo raw ordinaryHash D).packet hb by definition.
Apply UpperWalk.recover with UpperWalk.undoPlaced to identify
it with UpperWalk.packet 0 (TopReplay.mixed raw ordinaryHash).
The common mixed function then gives the common chain packet
map. Consequently the conditional branch above compares the
same physical test and the same release test on both sides.
All three branch computations now give equal ordinary options.

This immediately gives compatible WordAt for these two bytes.
Two witnesses for an optional ordinary word at the same
visible (tag,E,q) have the same ordinary history: erase the
lookup field of every annotated issue and retain its payload,
and keep reads as they are. The map is a left inverse of
annotate for any lookup function. Thus use the same es above
even when the copies have different openings. Obtain uniqueness
of OptionalWordAt and apply words_of_optional. Distinct
fallback tape words remain available when that common option
is none. Byte 231 uses separate deep and owner release
arguments.
