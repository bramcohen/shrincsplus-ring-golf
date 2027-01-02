# Installed key, opening and visible sign history (RL-18)

Use the normalized scan fallback and tagged failure mask from
`ReaderTagLeafProjection2752.md` and the word comparison in
`ReaderDecoderMask2752.md` (g6r7, #635). The following identities are
for the installed `PaidCopy` reference walk used by
`Uniform2752NonceVisibleInputs`.

## Installed key and tree

Fix a copy `x`, its member `t = x.member`, the common raw coefficient
table `r = t.val.2.1.1`, and a posterior reference hash `h₀`. Write
`h := ordinaryHash t` and
`p₀ := (TopReplay.normalized r h₀).getD (0,0)`. The trace facts are:

* The mixed hashes `TopReplay.mixed r h₀` and `TopReplay.mixed r h`
  agree on the leaf calls made by the former.
* The ordinary hashes agree on `TopReplay.keptScan r h₀`.
* For every query in `rootCells h₀ p₀`, the ordinary reply under `h`
  equals the reference reply under `h₀`.

The first two facts give equality of the optional scan results by
`FocusedFoot.extra_scan_fixed`. Apply `Option.getD (0,0)` to obtain
the equality of installed pairs, including a failed scan. Internally
`directRows` gets its pair from `scanInput`; the remaining row
updates preserve that pair. The root reads at `p₀` are not fixed
literal addresses: the first reply selects repeat 0, then that reply
selects repeat 1. The third trace fact applies to this successive list
through `rootCells_packet_congr`. Therefore

```lean
packetKey (ordinaryHash t) (directRows d hb t).signing.pair =
  packetKey h₀ ((TopReplay.normalized t.val.2.1.1 h₀).getD (0,0))
```

For a `PaidCopy` with the same coin, substitute this equality into
the existing `treeAt` formula in `visible_opening`. For an
off-mask completion, `scanOffMask` and `overlayScan` supply the
stronger scan and root stability directly. For the actual posterior
cleaning, the three trace facts still need the concrete member
transport.

## Opening for the tagged mask

Use `posteriorData` for the full salt word and the game, and set
accepted to `BankHistory.acceptedAt f` for the chosen fresh tag
before ordering rows. `directSource` reads that field and sets
selector to none. The winner constructor changes the accepted set
and is outside this construction.

On a salt-message cell write `y := ordinaryHash t (msg salt m)`.
Given the word lemma relating the posterior decoder to `pick`
followed by `held (acceptedAt f)` on this same `y), `Signing.digest`
is the posterior digest pointwise. The actual word equality comes
from the member/ordinary message transport. Agreement of salts after
`starts` and of the chosen game then gives equality of openings as
functions, by congruence. This is stronger than the lookup equation
in the current `Transported` adapter, which uses `x.head.2` on
both sides without proving it equals the installed digest.

Let `c := paidCopy d hb Q x`. On this opening equality,
`ordinaryReply` gives

```lean
∀ es m, c.payload es m =
  (c.lookup m).bind (fun k => (d.catalog x.member k).bind (fun row => row.pack k))
```

This identifies the payload on the raw reference path before
a desk is chosen.

## Sign consistency at visible history

For each pair of reference occurrences with a sign at the same message,
same tag, same annotated entries and same lookup, compare the outputs.
If the common lookup is none, both payloads are none by the displayed
identity. If it is `some k`, the two payloads agree exactly when the two
catalogs agree after packing a row for the common ticket. In
particular, one absent catalog result and one successful pack
disagree. This uses the raw lookup and includes the non-emitting
case.

Consequently, under the opening equation for every copy, the
catalog-output equality on those visible pairs is equivalent to
`SignTest`. For sufficiency take two occurrence witnesses in
`SignAt`, identify their indices and split on the common lookup.
For necessity insert the two occurrences as witnesses in
`SignAt` and rewrite their payloads using the displayed identity.
There is no need to identify the catalog entries themselves when their
packed outputs agree.

The other visible tests are already explicit in `VisibleDesk.Tests`:
common padding, forced framed values, and an intersection of allowed
options at each free unframed key. For the free word, a common option
exists exactly when either all desired words coincide or every
occurrence permits its own fallback. The library lemma
`panels_iff` turns those tests into one desk while preserving the
chosen key, coin and carry. The comparison uses the fresh
failure mask for the digest and keeps the caller's actual tape
fallbacks as reference data.
