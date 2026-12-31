# Interfaces for the unwritten reduction rows

Start from [FullRoute](FullRoute2752.md) after low runs and the live selector. Treat the
following as targets for new Lean source, including helper imports
and axiom queries. The conditional saving is 694076 bytes if every
target holds and all required dependencies are already allocated.
That scenario still exceeds 32 MiB by 3800427 bytes. No change to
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
`a89330c1ffeeee959f14529af3da40e090abbb82c984ca4a7f85c0eecec5325f`.
