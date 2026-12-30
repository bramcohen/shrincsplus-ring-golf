# Preserving the packer inputs at 2752

This refines item 1 of section 7 of SignLogAtRequest2752.md.

## Approach and estimate

Keep the two token words, the four quotient words, and the zero pads
together across retries. The 16 head pads and 36 path pads are distinct
and miss every reveal interval. The four quotient words are below the
stack. The Python check enumerates just these small sets. The change is
a proof invariant and adds no instructions, image bytes, or cycles.

## Proof

The selected source address bounds alone do not bound node values.
Apply Top.root_small to the root evaluation already available at boot,
then Top.quotient_lt twice. Keep the pair existentially with its mark
equality, Stored equations and both quotient inequalities. BootSpan
relates the entire pad range to initially zero memory. Transfer this
fact across firstScan by first_mem, as in BootSpan.first.

At a retry, transfer Stored by rewriting six addresses, and transfer
PadZero pointwise. Every additional word is in [5008,5040), at
0x70010, or in [0x70c98,0x710e0). These intervals miss scanner scratch,
the refusal log, the two salt stores, and every lower reveal range,
which lies in [0x70678,0x70c90). The heap writes must use their actual
lower bound of at least 0x710e0. The coarse lower bound 0x70000 alone
would allow clobbering pads.

The broad output frame permits writes within the path. Use the separate
HT3.PathFrame returned by ht3_run and Lower.to_reveal_framed. Apply
PathWire.same_of_frame, then compose with the reveal and advance frames.
For head pads use the 16 fixed exclusions in HeadTrail.blank, for the
four low words use the ordinary output frame. Forward the resulting
equality through the route frame and the retry frame.

## Elaboration cost

Factor the three intervals into a shared lemma. Use one symbolic Fin 36
index with pad_nat, constant list cases for head and root addresses,
and arithmetic on interval endpoints at call sites. No enumeration of
paths, execution steps, or machine states is needed.

## Earlier entry interface

For the separate fixed-segment startup, a successful TopBack identifies
the chosen pair and the seed words. It cannot by itself give either pad
values or bounds on the two nodes. Keep TopBack unchanged for the indexed
proof. For fixed-segment entry require PackedTopBack, adding PadZero and
the two quotient bounds only on success. These follow from BootSpan and
the root evaluation with the chosen-pair equality as above. A rejecting
return has no extra obligation. Reuse the stored pair in selected_counts,
transfer the six words through narrowing and seed setup, and then apply
the strengthened first-resume lemma. This uses two interval transports
and the existing count proof, with no second execution of startup.
