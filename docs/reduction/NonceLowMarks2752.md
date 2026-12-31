# Direct comparison of guard and saved siblings

At 7b31a5b38. This replaces the proposed common-start LowRun
obligations 5.7.4.3.3–4 and 5.7.4.11.2 for the actual byte proof.
Keep OrdinaryRows x a from firstSeeksWithRows alongside f in the
producer of NonceLowerReceipt2752. It is already used to invoke
Front.receipts. We need no equality between startups or traces.
For two receipts at one ticket, use Receipt.At.shared and Eligible
on both, as in NonceUpperAcross2752. In particular the accepted
values are equal and both U arrays agree at every degree at this
place. The proof uses that last fact at degrees other than zero.

## A forward statement for a series

Use the namespace and opens of SignLogRingReadSeries2752. Add the
following predicate alongside Series at each construction site.

~~~lean
def Follows (h : Hash) (hd : Word) (b n : ℕ) (rad : ℕ → Word)
    (X : ℕ → Node) : Prop :=
  ∀ e, e < n →
    Unary.decode (h (Unary.query hd (Unary.tag (w b) e) (X (e+1))))
      (rad (e+1)) = X e

def PaintedAt (h : Hash) (s t : MachineState) (b n j : ℕ) : Prop :=
  ∀ X : ℕ → Node, regs s = X n →
    Follows h (s.getMem 4096) b n (stepRadix s n) X →
    ∀ m, m ≤ 46 → ∀ k, k ≤ n → target s j m (w (b+256*k)) →
      atWord t (cell m) = X k
~~~

In Series.zero substitute k = 0 and use Turn.read at m with
the serial equation. Its hit projection returns regs s directly.
In Series.succ use the local names in SignLogRingReadStep2752.
At k = n+1 take exactly the proof of keep in the hit branch.
The two tags would otherwise coincide by target.tag_unique despite
the tail having smaller indices. Rewrite by keep, offCell and
Turn.read as there. This gives regs s, equal to X (n+1).

At k ≤ n instantiate the induction hypothesis at the same X.
For regs u = X n use read.step, turn.mem at 4096, turn.serial,
tag, tagDown fit, val.regs_eq and val.radix as in endAt. Substitute
the initial equality and apply Follows at e = n, since stepRadix
at n+1 is the initial radix. For e < n both the old and new
radices at e+1 are 131 by read.reset and e+1 ≠ n+1. The headers
agree by hold.mem at 4096. Thus the same Follows restricts to
the tail. Move the target by target.move hold. Pair this proof
with Series throughout its construction from the ordinary steps.
This is an induction on the construction, with no inference of
intermediate states from endValue.

## Carry the statement through the line

Add to Computed in SignLogRingReadColumn2752 the following field
with its existing parameters.

~~~lean
paint : ∀ X : ℕ → Node,
  (s.getReg .x31 = 0 →
    Unary.decode (h (pairQuery (s.getMem 4096) (w (initial i j+256*n))
      (labelPair s j i).1 (labelPair s j i).2)) 131 = X n) →
  (s.getReg .x31 ≠ 0 → ∀ v, SeedPort s v i j → seedRegs h v = X n) →
  Follows h (s.getMem 4096) (initial i j) n (capRad s n) X →
  ∀ m, m ≤ 46 → ∀ k, k ≤ n → target s j m (w (initial i j+256*k)) →
    atWord t (cell m) = X k
~~~

Use savedCell and PaintedAt for the run after ColumnStart. The
starting register equation is start.parent with cond.pair in the
zero case. Otherwise take the port and equality of start.fresh.
Move the header and target by f as in ColumnWay.result. The local
rad proof there holds for every index by the same case split, so
use function extensionality to rewrite the radix function.

In PrefixCells.step for the last column, use prev.guard, prev.frame
at 4096, the local same equation for labelPair and prev.test to
transfer the assumptions to cur.paint. Turn a port starting at u
into one starting at s by composing prev.frame with its frame.
For an earlier column reuse unchanged from the old.read branch
by serial_ne and target.tag_unique, then apply old.paint. The
empty case has no valid column. This supplies the field throughout
Line.cells, on the same logged line.

## Identify the forward values

Take the recorded metadata and path as in RowRead.fromLog from
OrdinaryRows.logged. Use params with this receipt, and depth_eq.
Write p for widen (packed x.p), S for sampled x.sk x.h, and h
for x.h. In each column i of row j take

    X e = limbs (U S h (p,j,i,e))

using the corresponding finite indices and arbitrary zero outside
their ranges. Here i < 2049, 2 ≤ j ≤ 45 and e ≤ n < 36 for
the visited degrees. Use the header equation of Retained.rowHeader.
Strengthen the descent in Uniform2752NonceAllRows with the following
paint calculations while keeping AllAt at each next higher row.
Use childFits on both children as in AllRows.turn.

* If j < 45 then tags.guard gives zero. Rewrite labelPair by
  label_move and AllAt at the children, then rowNodeAt. The
  first input to paint is the degree-cap calculation in parentClose
  through pairReply and decode131, before applying ordinaryClose.
  In particular n = Forward.rowCap j = (Bottom.cap j).val.
  For e < n use unaryReply, unfoldU and decode131 exactly as in
  ordinaryClose. The guard and seed exceptions are impossible.
* If j = 45, tags.seed gives nonzero and n = 35. As in signerRows
  and the proof of beforeOwner in ReaderPhysicalRows2752, compose
  the frames from the ordinary metadata through the current turn
  with the port frame. Apply portKey, portRead and seedLabel.
  This gives the second input to paint at degree 35. For e = 34
  use guardLabel with decode135, since capRad at 35 is 135.
  For smaller e use unaryReply with decode131, as in ordinaryClose.

Thus the strengthened field applies at each requested target.
Use the exact target proofs and digit bounds of RowRead.endLayer.
At column other A j with A the accepted value use m = j+1 and
k = Forward.value A j. At j = 45 additionally use column active A 45,
m = 0 and k = Forward.value A 46 + 13. The latter may be 35.
Use atWord_move after the line. This identifies the actual words
at the end of each row with X at those specified degrees.

For clarity, retain as the descent invariant at the start of row j
the equalities already obtained for rows m with j < m ≤ 45, and
for cell 0 when j < 45. Initially both sets of requirements are
empty. At a step keep them by LayerAt.upper and LayerAt.first,
adjoining the fresh equalities just proved. At the end all rows
2 through 45 and the guard are covered. This proof never uses
injectivity of a unary update.

## Compare the original packer triples

The two instances have the same A by Shared.accepted. Consequently
active, other and each digit or guard degree agree. Shared.place
and the two eligible U equations identify the node at each of these
locations before taking limbs. So atWord agrees between the two
ends of descent for cell 0 and cells j+1 for 2 ≤ j ≤ 45.

Use out.field and out.sibling (j−2) with cellSlot and slot_source
as in RowRead.surface. By copyWords the three lanes now agree
at the two copy outputs for the guard and each of the 44 siblings.
Their destinations are PackValue.addr 1 and addr (4+(j−2)).
Move through the stored KeptCopy.inputs and Held.left, using the
address bounds of FixedHead.move for these slots. Concatenate the
three equal words as in SignLogOwnerCopied2752.lanes. This proves
the savedSlot equalities below 48. Slots 2 and 3 are owner
replacements and require no conclusion here. With NonceUpperMarks2752
this covers the full saved component of Receipt.Fields.
