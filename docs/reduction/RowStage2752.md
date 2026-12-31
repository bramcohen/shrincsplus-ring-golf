# Audit of fixed reader rows

At main `a88bed3d6` the two sources below have the same bytes as
the corresponding explicit queue probes at `fe50881e55` on
2026-12-30 at 00:18:38 UTC. The job passed and both compiled
artifacts were present. The identifiers below are Git blob IDs.

| Source | Object |
|---|---|
| [Uniform2752ReaderRowStep](../../src/Uniform2752ReaderRowStep.lean) | `7c1a4d31191fdf90d7d5ebeb106e7368254ba294` |
| [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) | `06ce1aa37fe832bb46a0041452f6e7e72f09ce76` |

The scope is the four conditional constructors and their fields in
1.1.1.4.1–4. The enclosing application in 1.1.1.4 remains separate.
Matching the two sources gives no new build of the current target.

Fix one `D : Finset Query`, `hb : Bank.book ⊆ D` and `C : Calls D`
in the namespace and opens of Uniform2752ReaderRowsLog. The types
to instantiate at [physicalReader](../../src/Uniform2752ReaderPhysical.lean)
are witnessed by the following four terms.

```lean
(Ut₀ hb C : UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
(Us₀ hb C : UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
(Ub₀ hb C : UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
(Uo₀ hb C : OwnerRow (layoutDeep D))
```

For 1.1.1.4.1–3, apply Step.row with top, suffix and branch
respectively. Its six fields in order are Input, the isSome test
on prev, tag, the set of pairs exposing a successful tag and zero,
and the two agreement proofs. At the top the predecessor only
uses fixed cells by rec3_hi. At each descent next_hi extends the
agreement set by the current cells. This suffices because next
binds the frozen tag and reads only the block of its index.
For e_hi the predecessor agrees by hi, the table lookup agrees
by tau_fixed using fixed inclusion, and the carry extraction
has the same index. No property of a selected secret is used.

For 1.1.1.4.4 the seven fields are the pair of position and
carry, the dependent neighbour record, the rec0 projection with
zero default, restriction to the leaf block, equality of positions
conjoined with ownerExitOne, and the two agreement proofs.
rec0_hi fixes the projected carry including its default case.
For nb_F, each index lies in the position's fibre by leaf.own.
Function extensionality followed by congruence of Sigma.mk gives
the record equality.

To use each row as a function of the raw table and key, introduce
two ignored arguments as in [ReaderRowsLog](ReaderRowsLog2752.md).
This requires the *same* hb and C for every application. It leaves
the construction of C, UpperFacts and RowsPremise open.
