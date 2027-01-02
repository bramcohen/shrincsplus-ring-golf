# Supply seed visibility in the scan-domain price theorem

The scan-domain signer price uses one widened domain `scanDomain sk`
for every message. Its trace `atMessage sk tree0 mark0 m` is
`FreshCut.actual sk (Top.root Top.scanFull sk) m tree0 mark0`.
The projection of that trace to live status is definitionally

```lean
fun i g => liveAt SignerLog.sub sk
  (keyedView tree0 (Top.root Top.scanFull sk))
  (keyedView mark0 (Top.root Top.scanFull sk)) i (m, g)
```

Consequently for the live premise `hl` of the seed field in
`ScanInputs`, the supplier passed to `hfresh_installed` is

```lean
fun g hl => seedSeen_on_live sk m tree0 mark0 i j g hl
```

The supplier is polymorphic in the finite table, so it applies directly
with `D := scanDomain sk`. The cut, keygen computation, signer image,
and keyed views agree by unfolding `atMessage`, `actual` and
`msgTrace`. Thus `scan_laws` can fill the seed premise while constructing
the fresh stage field, and `ScanInputs` requires only skip, entry, step,
and the per-width stage input. The price theorem keeps its setup and
replay arguments on the widened trace.
