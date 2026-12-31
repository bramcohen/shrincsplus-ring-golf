# Report coverage for the queued owner sources

W21.200 covers the axiom report requests at
`f5eb03ca3bb91122a734ff7ddb30dd7e4fe8d380`. Select the added paths with

```sh
git diff --name-only --diff-filter=A 26e15596cf2725a727dd75a6e87b3492fb1b756b f5eb03ca3bb91122a734ff7ddb30dd7e4fe8d380 -- 'src/Uniform2752Nonce*.lean'
```

Read the resulting 102 committed blobs (435,354 bytes). This scope excludes
edits to preexisting files. There are 384 theorem or lemma declarations
and 389 column-one `#print axioms` requests. Count names per file with
multiplicity. Match by final component and review the qualification
differences. BuilderAcross qualifies leafFacts with BuilderReplay.
EndpointControl qualifies six names with SameFlags. PickedReads
qualifies four names with Receipt.MatchedChoices. ReachedReads prints
Shared.row for Receipt.Shared.row. Every declaration has a corresponding
request by this text check. The additional requests name four definitions
(reference, marks, run and HitAt) and the mixedMoves instance.
Only the queued Lean reports can confirm resolution and actual axioms.

Count complete lines with LF starting in column one. Across the files
`open ` contributes 52,942 bytes, `set_option ` 13,173, `namespace `
9,822, `end ` 8,850, `attribute [local ` 1,424 and
`noncomputable section` 968. Of these 87,179 bytes, 61,478 repeat
an identical earlier line. Each file has its own scope, and the same
directive may be required at several positions. This count earns zero
credit for source savings, time and μG. No directives have been removed.
