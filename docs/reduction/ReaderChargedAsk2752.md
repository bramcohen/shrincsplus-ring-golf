# Map each installed charged step to the corresponding row-7 fee ask

The row-7 route compares the cardinality of `r6ActiveSet` with
`row7FeeSet`. Keep the same suffix index. A charged index always
has an ask, is unframed, and is either padding or a cache miss.

* First is an ask satisfying Form with an empty cache entry. Use
  the existing `unframed` theorem on Form.
* Star is an ask at `starQuery`, definitionally the padding query.
  Use `padding_unframed`. This covers repeats of padding too.
* HitMid and the nondeep part of HitDQ are asks with a cache miss.
  Their decoders identify the query with `ringQuery r` by
  `dec_enc`. This has low byte 231.
* DeepEvent, including the deep part of HitDQ, is an ask with a
  cache miss. A successful `deepAt` gives the query word's value,
  and `deep_low` gives byte 231.
* HitUp is an ask with a cache miss and membership in `GD.U`.
  In the installed `GD`, the upper data are those of the
  prepared member's ordinary menu. Installing the genuine
  table and filling the gate change the table field, not U.
  Apply `Physical.upper_low` to that menu's actual upper data.
  The possible bytes are 0 and 4.

Bytes 0, 4 and 231 are unframed. If frame succeeded, `frame_eq`
would identify the packet as `msg`, whose low byte is 3. The
last none branch of the classifier is excluded by its isSome
hypothesis. This proof uses the installed upper header, since the
abstract UpShape property does not exclude an upper cell with
low byte 3.

Now fix a source copy with the matched history, panel tree, tape,
digest and opening used by `row7FeeSnap_of_matched_ask`. At each
charged index the source walk supplies the ask above. The run
equality transports its exact query and cache test to the copy.
Apply `row7FeeSnap_of_matched_ask` at the same numeric index. It
gives membership of the corresponding Fin index in `row7FeeSet`.
The map taking Fin indices back to Nat is injective, and the
`r6ActiveSet` is a subset of the image just proved. Taking
cardinalities gives the required fee count. This also covers an
empty suffix.

The charged-ask theorem needs no correspondence to the panel.
The cardinality comparison is conditional on the matched run and
panel inputs. It closes the cache and frame conditions on the
charged steps, and does not choose the response panel or a mark.
