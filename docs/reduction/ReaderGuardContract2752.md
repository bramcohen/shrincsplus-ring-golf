# Coalesce terminal Product edges by the sum of their two indices

W21.82 operates at stage j=10, after the W21.63 interval cut.
It uses only the terminal guard identity. It works with either
the original guard or W21.80. It does not change stage three.
Keep the full edge table and the existing metadata checks.

## Terminal lookup

Use CellCommon at 315d20a4c with its opens.

~~~lean
theorem guard_fibre (q : ℕ) (g : NatBank) (k x y m older r : ℕ)
    (e f : CompactEdge) (hs : e.a + e.b = f.a + f.b) :
    let u := nextStateKXY k x y m older e
    let v := nextStateKXY k x y m older f
    guardNumWith q g u r = guardNumWith q g v r ∧
      guardDen q u = guardDen q v

theorem guard_dot {α : Type} (z : α → ℕ) (v : α → ℕ)
    (a : α) (es : List α) (h : ∀ e ∈ es, z e = z a) :
    (es.map (fun e => v e * z e)).sum = (es.map v).sum * z a
~~~

Let l=e.a+e.b. At the successor the center count is k+m−l
by associativity of truncated subtraction, the sum of the next
two coordinates is y+l and the final coordinates are x,older.
Both guard functions use these coordinates only through these
four quantities. In particular the count used by arrivals is
q−(k+m−l)−(y+l)−x before subtracting older. This proves both
equalities by rewriting. It holds for arbitrary g. When two
addresses are both retained, the guard builder therefore gives
the same ceiling at all 49 lanes. By equality at every step
of the fold it gives the same padded pair. Packing the batch
preserves equality by applying the result to each q.

Use a representative edge from the actual group. Replacing
the pair by (a,b)=(0,l) could leave the retained support.
For example at k+m=l=1 this replacement gives next k+y=0
whereas (1,0) gives next k+y=1. Also the identity need not
hold for a general nonterminal page, which could read the
two coordinates separately. Do not move this grouping to
earlier stages without another invariant.

## Both products

Group each shape 5 list separately by l, keeping multiplicity.
For guard_dot induct on es. Nil gives zero. In the cons case
use h at the head, the induction hypothesis on the tail and
right distributivity. Permuting to contiguous groups respects
the original sum by commutativity. More explicitly a fold
into lists indexed by l places each occurrence in exactly
one list. Induction on the input list gives the sum over
those lists equal to the original sum by adding the head in
its unique destination.

Apply guard_dot twice to the PC products before projection.
In the dense product z is the packed top word, v is the
edge total plus R times the flat weight. In the convolution
z is the packed padded word and v is the edge polynomial
at the PC offsets. For each nonempty group store the first
edge's indices and sums of these multipliers. Numeric zero
polynomials can still be skipped. The two natural sums are
unchanged exactly, so the PC bit bounds and the final shift
apply without fresh slack. This does not allow checks on
the representative alone to certify other successor addresses.

## Arithmetic and price

Use the generated merged.py and original report of
ReaderShiftMerge2752 at 5cd3b58a9.

~~~sh
python3 -I -B docs/reduction/scripts/ReaderGuardContract2752.py < "$scratch/merged.py" > "$scratch/gcontract.py"
python3 -I -B "$scratch/gcontract.py" "$rows"
~~~

The replay checks equality of every grouped successor pair
on all live reads before using just the representatives.
Shape 5 has 1911 edges forming 509 groups within the lists.
At stage 10 the number of edge visits falls from 97704 to
34782. Nonzero convolution calls fall from 68037 to 25089.
All stages together need 736032 edge visits, with the old
per-shift metadata still charged. All 33 Product rows and
targets agree, giving 28079.496725589, 9623.986783155 and
7034.283003746 μG for the full 84 rows.

Generated program SHA-256
ceb248fa2f18deb9a5fe22b0b2f70a8aea685d668666bfc9ba273839fa2ff624.
Report digest with LF
53aa9305781de17c0b34833916fd9859726b96ff7bb932cff95f3ee9ae341f9f.

Use the same PC visit sensitivity as W21.63, restricted to
the 62922 newly eliminated visits. The gross saving is
5372.37 · 62922 / (2 · 822160) = 205.580584 CPU seconds.
Reserve 55.580584 seconds for grouping, representative checks
and integration, giving −150 CPU seconds at +18000 B and
zero μG. No new launch saving or change to the guard price.
At zero displacement this costs the reserve. Reprice if the
terminal stage is already fused into its guard producer or
the grouped multipliers take longer. No Lean timing claim.
