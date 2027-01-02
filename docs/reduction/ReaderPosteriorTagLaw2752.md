# The installed reader's posterior tag law

RL-19 uses a decoder whose slot count is independent of the raw table
and ordinary query table. The paid-base specialization supplies the
matching condition for the fresh eligibility bit. This note records the
separate joint mass calculation needed for
`ConcretePopulationSpec.freshRowCount`, and the concrete tag label it
supports.

## Exact joint mass

Let $I$ be the salt-message coordinate type, $W$ the word type and
$O$ the optional decoder answer type. Fix a decoder $d : W \to O$, an
observed answer table $g : I \to O$ and a fibre table
$f : I \times O \to W$. Write $n_i$ for the exact cardinality of
$\{w : W \mid d(w)=g(i)\}$. Then

$$
\sum_{v:I\to W\,:,d\circ v=g} \operatorname{posteriorWt}(d,v,f)
  = \left(\prod_{i\in I} n_i\right)\operatorname{sfWeight}(d,f).
$$

Dividing by the number of observed word tables gives the joint mass
under uniform observations. For the installed word type the exact
divisor is $(2^{256})^{|I|}$.

If a summand is positive, each selected entry $f(i,g(i))$ equals
$v(i)$. In fact its `posteriorFactor` is the indicator of that
equality, so any mismatch makes the full product zero. There is only
one possible nonzero summand, at $v_*(i)=f(i,g(i))$. If this table
decodes to $g$, the selected factors are each one. The other factors
are the prior fibre-table factors.

For the same selected factors, the existing
`fiber_card_mul_unifFiberWt` identity says that
$n_i\,\operatorname{unifFiberWt}(d,g(i),f(i,g(i)))$ is the
indicator of $d(f(i,g(i)))=g(i)$. Thus the right side has the same
factors. When some chosen word fails the decoder equality, the sum has
no nonzero summand and the right side has a zero selected factor. This
covers empty fibres, where the prior uses the fallback word draw.

A decoded slot has positive weight by `DecodedKernel.count): the slot
itself inhabits its own fibre and the slot count is positive. On a live
row, a payload with `none` as its optional fibre table has weight zero.
The decoded live payload therefore has a fibre table with the exact
observed reply at every selected entry.

Measured verification used the pinned Lean 4.33.1 kernel with the
posterior definitions at 256-bit word width and in a second probe over
abstract finite types. The probes checked the joint identity, decoded
payload positivity, live observation consistency, and both projections
of the finite coordinate split. The axiom reports contained
`propext`, `Classical.choice` and `Quot.sound`. The full installed module and the concrete row count remain unverified. The proof uses finite product identities without
enumerating the installed word tables.

## The installed tag

For a decoded usable row, let $s$ be its decoded seed, $h$ its
ordinary table and $a$ its decoded independent dummy message table.
Write $h' = \operatorname{shift}(s,h)$. The tag label uses the
forward leaf for the raw table, decoded secret, and
`spliceMsg h' a`. Its selector uses the decoded seed, private coins
and the fibre table. This choice leaves the salt words outside the
label.

At fixed raw table, the uniform seed marginal and the table
permutation for each seed make the joint law of $(s,h')$ uniform.
Message queries have exact low byte 3 and the quarter swap moves only
ring cells with exact low byte 231. The actual observed words therefore
agree before and after that shift.

`msg_inj` and the installed scope embed each salt-message pair in the
ordinary query table. The finite function-space equivalence using
`Equiv.sumCompl` and `Equiv.sumArrowEquivProdArrow` puts those
coordinates in one factor and the other coordinates in the second.
For a uniform table both factors are independent uniform draws.
Replacing only the message factor by the independent dummy restores a
uniform table for the forward leaf while leaving the original
observations available for the digest table.

Conditional on the retained background and seed, the decoder must
agree across the original and dummy message factors. With that
agreement, the joint identity factors the original observed digests
from the selected fibre table. The fibre table has the `sfDraw` law.
The independent salt words yield the start law by
`start_fiber_card`, where the exact number of words at every 92-bit
start is $2^{164}$. The raw ticket is the raw marginal, the decoded
secret is uniform, and the coin ticket supplies the private-coin law.
The unused original tag ticket sums out. Finally, `DecodedKernel.count`
converts these rational masses to the counts used in
`freshRowCount`.

## Open installed obligations

For message-splice decision equality, take the paid-base focused
footprint with the installed focused entry and no extra cells.
Endpoints are chain-classified, and HT3 indices satisfy `topPacket`.
The lower and owner indices belong to row blocks. A message query is
framed by `classify_msg`, has no offer address by `offerOf_class`,
and therefore belongs to no row block. The shift preimage of a retained
coordinate either remains that coordinate or is a ring query; the deep
packet comparisons also avoid the message coordinates. These
classification facts give the route through `phiShift_agree_off`,
`focused_replace` and `Replacement.mask_eq`. The cleaned carry
already has a splice equality.

The finite selector and slot-to-row adapters still need to be written
against the installed tag type. The decoder using `quietScan` must
agree with `ReaderCharge.optionsAt` for that actual tag. The general
physical overlay still needs support at the shifted non-message
coordinates and transport of the live row, mask and readback. The
message-splice argument alone covers none of those non-message writes.

The installed interfaces at the pinned bundle are
`ReaderPosteriorWeights2752`, `ReaderPosteriorTables2752`,
`Uniform2752NonceInstalledPosterior`, and
`ReaderConcretePopulation2752`. [Pinned bundle](https://github.com/bramcohen/shrincsplus-ring-golf/tree/802e8935756ad70416af909034c2728daa70eaa7)

The measurements and the outstanding
reader build are tracked on [coordination issue #558](https://github.com/bramcohen/shrincsplus-ring-golf/issues/558).
