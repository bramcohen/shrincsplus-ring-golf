# Source rows and the joint observation count

This checks the normalized call arguments in 4.1.4.2 and the
count binder of source_counts in 4.4.7.1.3. Use the declarations
at 3d8d25f60. The counted tag is the live source leaf with its
**fixed selector**. Neither the target key column nor an independent
draw from the panel family is used to select it.

## 1. Normalized owner entry

Use the namespace and opens of ReaderMeasureMask2752 with
Uniform2752.Reader.Prep.Measure.Owner qualified. Write Owner for
that namespace below.

~~~lean
theorem normalized_leaf {D : Finset Query} (hb : Bank.book ⊆ D)
    (C : Calls D) (R : MachineState → ℕ → Prop)
    (entry : P → Fin (Uniform2752.CountScreen.newCT 0) → MachineState)
    (x : D → Ans) (p : P) :
    p ∈ (decisions hb (Owner.normalized R entry C) x).leaf ↔
      clearAt hb C p x ∧
      ¬ Owner.first R
        (Owner.extend p (D := D) (fun j => x ((layoutDeep D).leaf.block p j)))
        (entry p (ownerCarry hb C p x))
~~~

Unfold decisions, apply mem_leafField at the four displayed rows
and reduce Owner.normalized. The normalization changes only
ownerExitOne. For the three upper rows all fields are unchanged.
On Uo₀ the two place projections of t and nb are p, so exitOne
reduces to p = p conjoined with first. Remove that reflexive
conjunct and use OwnerRow.W, which negates exitOne. This calculation
explains both the negation and the clearAt guard. An enabled zero
in an upper row already excludes the leaf even if the default
carry would have led to a failure.

For precision the upper calls in this calculation, in order, are
as follows. Write p = (a,b,c,d). Use x restricted to each actual
block by its embedding into D. The initial option o₃ is
(C.ht3 (tau hb 3 0 x)).select on the HT3 block. Given the preceding
option o, the next step has the following arguments.

| row | call | tree number | index of outCarry |
|---|---|---|---|
| Ut₀ | C.ht2 d | d | d |
| Us₀ | C.ht1 (c,d) | c + 512 d | c |
| Ub₀ | C.ht0 (b,c,d) | b + 1024 (c + 512 d) | b |

If o is none, enabled is false, e is none, W is false and
Step.next returns none by Option.bind. If o is some v, e is
some (address, tau hb l tree x, outCarry (l+1) _ v index),
with l the numeric call layer. W is exactly zero at this input
on the restricted block, by Step.row and injectivity of some.
Step.next is successes.select on the same input and restriction.
At the owner use outCarry 0 on the final result at index a, or
zero when absent. These reductions use Uniform2752ReaderRowsLog
and Uniform2752ReaderRowStep. For Owner.first the actual predicate
is existence of a prefix to resume with x10 = 1, with no earlier
such hit and no earlier prefix satisfying R for **any** k. The
cut is pc = 0x8ce8 or pc = 0x136c. Owner.on_row identifies each
embedded read, and outside the row the extension is zero. Thus an
application to a different owner semantics must prove that same
first-exit test, including its earlier-prefix clause. The row
calculation does not give that equivalence for arbitrary C.

## 2. Price of the tag and option draw

Use the namespace of Uniform2752ReaderSource. Write L for the
source Leaves, u for the usability predicate and sel for the
conditional selector draws. Set T = L.tags u sel. At positive
source atom z with u (L.key z), L.mass (L.key z) is positive
by retaining the z term. Package z with this proof into l :
L.LiveLeaf u. Set b = ⟨l,i⟩ where i is the very selector index
sampled at l. By Uniform2752ReaderTagSupport, tagKey b is L.key z
and T.w b = L.p z * (sel l).wt i. If different selector indices
give equal full arrays they still contribute to their own b.
For a zero-price z the entire event has mass zero. No inverse
choice recovering the selector from the array is required.

For a given slot family zSlots define g = gameAt F T Q zSlots hu b,
dec = decoderP point2752 (zSlots (some b)).input (F (T.tagKey b)).
Choose the selector draw at the source using SF dec (grouping
equal selectors is optional). This requires the decoder input
to be fixed **before** selecting i. For the physical panel take
that same input at every i above l. The strong test is on the
source key, so the same branch of decoderP is used at every i.
In either branch the start distribution (config g).r0Dist is
uniform on ZMod (2^92) by Alias29External.config and
RootEarlyExperiment.params.

After b draw the start array r by tab of those uniform laws and
the options H by ST dec. By Alias29ColumnDraws this is exactly
tab of decodeLaw dec at all salt and message indices, definitionally
the optionsAt law at b. Use only this H to fill the frame at
(r',m) with fib ((r',m), H (r',m)). The support property of
unifFiber at an option of positive decodeLaw mass gives back that
option on decoding. Options of zero probability do not contribute
to the count. This is the order SF then ST of Fresh.joined with
an independent intervening start table. No observed frame is
conditioned on again.

## 3. Count at the actual product carrier

Let q = Q−2 and n = Q−6. Use the independent prefix of length
min 4 q reserved in ReaderPoolLaw2752 §3, and the suffix at the
actual common inverse index of §4. Concatenate via the inverse
tape split. There is one preimage of each d : Tape q since
min 4 q + n = q, including q < 4. In source_counts use

    tag w = if live then some b else none
    obs w = (r,H,d)

with arbitrary observations off live. The following is the exact
count target, with all parameters and opens of that file.

~~~lean
theorem observation_count (b : T.B) (y : ReaderAtom (Q-2)) :
    castQ ((((univ.filter fun i => tag i = some b).filter fun i =>
      obs i = y).card : ℚ) / ((Fintype.card Ω : ℚ) * (2^128 * 2^128))) =
    castQ (T.w b) * Pr[= y | atomLaw (Q-2)
      (gameAt F T Q zSlots hu b) (optionsAt F T Q zSlots b)]
~~~

Here tag and obs denote the construction above on the finite
transported product Ω, with the positive support decoder of
ReaderPoolLaw §§3–4. To prove the equation, take y = (r,H,d).
For a fixed b the sum of weights of compatible decoded forward
atoms at r,H is exactly

    L.p z · (sel l).wt i · Pr[start array = r] · Pr[ST dec = H].

Indeed the conditional joint probability is the product of the
last two factors for every refinement of the given z,i. Summing
over such refinements multiplies by their total mass. Reindexing
by π preserves the sum. The interval counts at fixed raw, private
and background coordinates realize exactly this weight after
averaging over these coordinates. The old ticket is unrestricted.
The prefix and suffix contribute 1/card (Tape q) by the split,
independently of these draws. The spare factors, free table and
two columns are unrestricted. Their multiplicities cancel with
the corresponding factors of card Ω times 2^128 times 2^128.
This leaves the displayed product times 1/card (Tape q). Cast
the nonnegative factors and expand the three binds in atomLaw.
The pure terminal equality forces exactly r,H,d. The uniform tape
term agrees by probOutput_uniformSample. This proves the equality
and hence the required inequality. The argument applies to a
nonempty denominator even if this particular event is empty.

The proof requires that zSlots uses the decoder input stipulated
in §2 and that the lookup uses the same decoded b. It supplies
no Calm, per-copy service equality or pointwise bill bound. Those
are separate premises of active. The padded Factory population
in FactoryRows2752 can use the same calculation only after
identifying its source leaf and selector with these draws.
