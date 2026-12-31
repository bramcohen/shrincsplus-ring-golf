# Interfaces for the unwritten reduction rows

Start from [FullRoute](FullRoute2752.md) after the Walk and execution changes. Treat the
following as targets for new Lean source, including helper imports
and axiom queries. The conditional saving is 694076 bytes if every
target holds and all required dependencies are already allocated.
That scenario still exceeds 32 MiB by 861976 bytes. No change to
FullRoute, μG or time is booked here.

| Section | Rows | Forecast B | Ceiling B | Difference B |
|---|---:|---:|---:|---:|
| [1 Security](ShellSecurity2752.md) | 199 | 322944 | 96000 | 226944 |
| [2 Composition](ShellComposition2752.md) | 132 | 64200 | 24000 | 40200 |
| [4 Installed source](ShellInstalled2752.md) | 458 | 473701 | 222000 | 251701 |
| [5 Nonce and verifier](ShellNonce2752.md) | 425 | 288674 | 145000 | 143674 |
| 9 Shared comparisons | 96 | 96557 | 65000 | 31557 |
| All | 1310 | 1246076 | 552000 | 694076 |

Use the same fixed member before selecting the key halves. The
comparison in section 9 needed to share a layer can be exported
directly in Nonce.Installed with the opens of ReaderInstalledSource.

```lean
theorem sameLayer {V : Type} {d : Menu V} {S : Loc → BitVec 256}
    {h : Hash} {k k' : SecretKey}
    {g g' : ReaderGateP CappedWriter.size Empty V}
    (a : Attached d S h k g) (b : Attached d S h k' g') :
    g.Δ = g'.Δ ∧ g.fams = g'.fams :=
  ⟨a.layer.trans b.layer.symm, a.families.trans b.families.symm⟩
```

In fact use a.layer directly for hΔ with the ordinary layer as the
common target. In attachedExpanded the inverse index is (P.link n).symm
ω and has no key arguments. Instantiate twice at this same ω. Its
ordinary menu, seed and hash are identical by construction. The
result is equality of the whole layer including gateOther on all
histories. This avoids a pointwise proof restricted to histories
visited by the machine. gateFields supplies M, hid and U, while
Menu.live and the installed placement justify the upper gate.
Fixed source does not imply equality of secret keys, installed hashes,
free labels or builder runs. In particular do not apply sameLayer to
two distinct inverse members merely because their projected bases agree.

Reserve 12000 for 9.1, 9.6 and 9.7 together, 12000 for 9.2,
6000 for 9.3, 23000 for 9.4 and 12000 for 9.5 and the common
application. Keep two independent reached builder inputs and the
bounded tree and seed comparisons. For one catalog at a shared ticket,
compose the two bind-pack equations in opposite directions and apply
Option.some.inj. The hard part, proving both equations for actual
outputs, stays in section 5. Keep the two history comparisons to one
model suffix separate. For the middle projection retain stability
under changing one hidden coordinate and the pairwise mass inequality.
Do not demand pointwise equality of adapted histories.

## Integration order

Build the source law and the direct rows before any readout. Construct
Room once. Choose one back table and readout. Feed this pair to the
writer, the catalog, the fee proofs and transfer. Close the verifier
and linked population on this draw. Finally instantiate GridBounds,
then FixedLog and the aligned submission theorem. Any new source
needed to enforce this order consumes the corresponding ceiling.
Exclude optional shot and alternate control proofs only after
verifying the full import closure.

Run `python3 -I -B docs/reduction/scripts/ShellInterfaces2752.py`
against this census. Seven lines, SHA256
`3a0f8bdbccde3d0ffac853769a5e397f94453fb660365c7895279e80ead3c78a`.

## Partial raw measurements

Pass `--direct` with the referenced Git objects available to reproduce
these extra lines. Each entry is incremental Lean source on its
indicated base. These figures exclude the earlier producer stacks,
manifests and notes. They assume existing dependencies remain allocated
elsewhere and do not imply linked savings. All ceilings still apply.

| Section | Raw B | Room B | Source |
|---|---:|---:|---|
| 1 | 20,937 | 75,063 | [Visited reader](VisitedUniform2752.md) 2033e2717 and [pool score](PoolScore2752.md) a35feb8ff |
| 4 | 4,108 | 217,892 | [Split payment](FractionalSource2752.md) a35feb8ff |
| 5 and 5.1 | 14,354 | 16,646 | 5ea4461d9 through 09fb8e3a4 |
| 5.2–3 | 18,638 | 2,362 | through 10bf0118d |
| 5.4–6 | 8,197 | 5,803 | through 711dfa15e |
| 5.7 | 40,521 | 479 | through e4b11afe7 |
| 5.8 | 4,628 | 21,372 | 3d72564d9 |
| 5.9 | 4,106 | 7,894 | ef8f0414e |
| 5 ranks and observations | 191,886 | pooled | e4b11afe7 to 5748845e0 |
| 5 traced comparison | 291,829 | pooled | 5748845e0 to f5eb03ca3 |
| 9 | 3,379 | 61,621 | 48f281f1c |
| Partial total | 602,583 | −50,583 | Already over all ceilings combined before section 2 |

The first line includes the 35 byte reduction in ReaderMeasureDescent
against 09fb8e3a4 for reusing the existing carry. The owner and
measure stacks themselves must be retained separately. Section 5.7
includes both catalog helpers exactly once and excludes an unrelated
30 byte cleanup. The first six section 5 entries total 90,444 of 145,000.
The second tree now includes the rank work. Take the difference
between the two tips on 76 files. Both tips include the namespace
fix. Add the rank increment once. The sum is the single difference
of 483,715 from e4b11afe7 to f5eb03ca3. No separate overlap
deduction remains. The direct release and tape files in 5.8–9 are
absent from this tree and still charged separately. Charge the later ranks, observations,
traced receipt and comparisons in full, including the ordered lookup
and the payment changes. This puts section 5 at 574,159 raw bytes,
429,159 over target and 285,485 above the FullRoute forecast even
before the remaining physical witnesses.
At the other original forecasts this makes the gap 1,841,537 B.
If the other targets hold and section 5 stops here, the gap becomes
1,291,135 B. Adding the optional [mask permutation](MaskPermutation2752.md)
at 0ed8bff50 costs 4,625 B and raises that gap to 1,295,760 B.
This still needs a physical proof of pooled stability. Do not assume this is a final cost. Reconcile shared
payment work with its producer allocation and measure the integrated
imports. No unmeasured row is certified to fit.
