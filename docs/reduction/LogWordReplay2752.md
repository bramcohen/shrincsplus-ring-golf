# Sparse replay of the installed log image for packaging

At e49efa6c6 SignerLog.changed already lists the 134 changed
indices among the first 7964 instructions. Keep the original sources
for the reference build and replays. In particular fs_owner_reserve
and SignLogRingComparison read the payload as hex literals. Several
other replays parse the complete log instruction literals.
Compact only the final packaging copy after replay.

In Alias29.U2752.SignerLog use the following audit with the original
code. The first input to patchRows is the list of changed indices and
the second contains the replacement values followed by the 42 new
words, all as naturals. The output is 125 blocks of 64 words followed
by one block of six. Use the same blocks function as in SignLogCode2752.

```lean
def patchRows (ix repl : List Nat) : List Nat
def edits : List Nat := (changed.map fun i => (code.getD i 0).toNat) ++
  ((code.drop 7964).map fun x => x.toNat)

theorem replay_eq : code =
    blocks 32 64 (eval% ((patchRows changed edits).take 125)) ++
    blocks 32 6 (eval% ((patchRows changed edits).drop 125))
```

Initialize with the earlier Signer.code as naturals. Fold over the
zip of ix and repl, setting each numbered position to the replacement.
By induction on the prefix of edits, a position already visited has
its new value and every other position has its earlier value. The
next index is in bounds and distinct from every earlier index.
Compare the changed list with the exact list of differing positions.
Thus after 134 edits the first 7964 words agree. Append repl.drop 134.
The last 42 words are precisely the outstanding suffix.

At each block start take up to 64 words and fold right by
x + (acc shifted left by 32). By induction on the word list,
shifting by 32*i and taking the low 32 bits recovers the ith word.
The last block has 8006−125·64 = 6 words. Hence the literal lists
obtained by evaluating the proposed blocks reduce to the originals.
Check by reflexivity against the old code. For the archive replace
edits with the 176 extracted words, and remove the old code before
naming the replayed list code. Preserve length and layout proofs.
Compare every output byte and pin both image digests in the generator.
This claim concerns equality only. No change to the signer or its cost.

Run scripts/LogWordReplay2752.py with a fresh output directory for
the three Lean files, or no argument to print only the measurements.
It reads the pinned git objects at e49efa6c6, e8da4100f and 1efcc8717.
The four output lines have SHA256
`9601a177700244c7e82075e47bee876463ccbcdeadd0558ccb6b21a331592e1a`.
In a separate packaging copy at the indicated image revisions,
replace the two signer providers and add SignerPayloadBlocks2752
to the module list. Keep the generated files out of the reference
checkout. Re-run the packaging build on those exact files. Neither
the source comparison nor the separate equality audit validates
the layout and dependencies of the packaging copy.
