# Owner sweep after a successful child draw

The initial reload costs 15 steps. Each matching partner needs at most
19 steps through routing and 19 more on resume. Reserve 18 steps to
leave the bucket. Thus a full 256-entry bucket needs at most 9,761 steps
in addition to the incoming prefix, the continuation reserve and the
callbacks charged separately by the traversal.

The partner paths are supplied once on the raised parent, before reload.
The resulting sweep carries the context and conditional selection at
every offer. Exhaustion gives a prefix to the next seek and a frame
comparison with the raised parent. A cut or a successful callback does
not require reaching the end of the list.
