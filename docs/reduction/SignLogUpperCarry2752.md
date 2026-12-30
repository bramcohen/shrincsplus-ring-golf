# Bounding a carry read from a recorded stage

For either l = ht2 or l = ht1, let b be the base place of p and c the chosen place of p at l. The first coordinate is zero on both. Fix a boot-ready launch v, any supplied target y and **any** hash h. Prove

    (evalWithAnswerFn h (run v l y b)).1.pc = successPC l →
    readTarget (evalWithAnswerFn h (run v l y c)).1 < Lower.divisor (lower l).

This statement is for isolated invocations. In particular there is no assumption that an actual paid history has reached the chosen place.

1. Obtain both request prefixes by top_request or restart. Each costs at most 5523 steps. The requests have equal seed from canonical decoding at 16 and 24. Their packed positions have the same quotient after the tree shift and after the parent shift, and the parent digit coincides. Both have zero pad and the same path cursor. The targets agree immediately for restart. At ht2 the decoded heaps retain the same saved top path, so savedLabel gives the same target.
2. Use A5.builders on the two requests and setupSeek on each result. The inputs agree and CallSide.atSeek supplies Side. Apply together to the base, with the callback address justified by its preserved request fields. Instantiate its universal second run on the chosen state. Both finish with the same tag. Prefix costs fit the cycle limit with 7000 steps to spare by request_room and initialRoom.
3. The empty tag contradicts base success by base_zero. For a heap tag the chosen Won supplies a Picked by pairing with itself. Move the chosen request's Saved frame through the preserved words and apply Picked.inputs. PathWindow.cut gives a complete successful prefix, with cost at most 684 times depth plus 682. Thus path_target gives a remainder modulo the divisor.
4. The stage flag concerns the base at the projected hash, whereas the carried word comes from the chosen invocation at the hash recorded on that base. Apply Record.replay to the base itself, whose queries are tautologically covered. Hence base success holds at the recorded hash as well. Apply the preceding implication there. This avoids assuming that a chosen invocation under the projected hash succeeds without a trace argument.

By Reached, the predecessor flag needed for each lower stage is true. Its divisor is precisely the receiving newCT (55713 or 55563). For ht2 use the saved top label modulo 55304. The launch is constant on replacement of a row because common queries have no row address. Therefore the target is fixed before drawing the row, and every RowEntry has this carry. With fixed_inputs, model_lists and request_order this yields row_prepared for every good, nonoverflowing draw.
