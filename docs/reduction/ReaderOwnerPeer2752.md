# Compare all owner paths through the callbacks

W21.179 at 07fd35fc9 follows AuditReaderTicket2752 at bbab84d69
from pathAt to the two comparisons on the same source. Use

~~~lean
def InTree (D : ℕ) (s : MachineState) :=
  ∀ w : List Bool, 1 ≤ w.length → w.length ≤ D+1 → Entry (ptr s w)
theorem after (done : Done l s i a) (safe : InTree D s) : TreeEq D s i
theorem across (peer : PeerView x h A c L s t j)
    (count : h.count = 2^(D+1)) : TreeEq D s j
~~~

At length k the pathAt witness lies below 2*h.count by
monotonicity of powers and has positive index. At.occupied and
the layout inventory give Entry. For either comparison use the
same induction on the last bit. First use snapshot and, on the
right, Roots for equality of the initial addresses. For a longer
path use ptr_append with equality of the previous children.
At the now common pointer read offsets 0,8,16 through Done.frame
with Entry bounds as in query_after. On the right, Cell.low and
Cell.high supply the two initial word equalities and PeerView.copied
already includes the offset 16 comparison. Transport InTree along
pointer equality. This also gives TreeEq D v i from Done l v i a
and InTree D i by applying the same induction from i to v with
the frame equalities reversed, then symmetry.
