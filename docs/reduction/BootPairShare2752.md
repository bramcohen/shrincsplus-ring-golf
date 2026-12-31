# One insertion witness for fixed and live consumers

For both match_insert and match_one retain the original fixed theorem
as a projection. Moving the boot version verbatim upstream would form
a cycle through BootEvents and require AgreeAt in the fixed proof.
Instead move Paired and AgreeAt.after to HT3WalkMatchInsert before
match_insert. Its prerequisites AgreeAt, frame_lt and TopSeek.Write
are available on the walk path. Open Uniform2752.JoinLabel locally.

Use a proposition describing just the two actual changes.

    inductive PairMove (h : Hash) (s v : MachineState) : Prop
      | mk {t u : MachineState} {w : Word} {j n m : Nat} {b : Word} :
          s.getReg .x4 = frame j → TopSeek.Write s t w →
          t.getReg .x4 = frame j → 2 ≤ j → j < 412 → n < cap j →
          listEnd t j = listStart t j + 32*n → Store t t u v n b →
          Fits m → TopHash.modulus t = divisor m →
          InList t (2*j) (t.getReg .x17) →
          InList t (2*j+1) (t.getReg .x18) → Paired t →
          TopHash.Saved t u (h (TopHash.packet (TopHash.pairWords t)))
            (t.getReg .x17) (t.getReg .x18) m → PairMove h s v

The two new theorem signatures are specified by literal substitution
in SignLogHT3WalkMatchInsert2752.match_insert and
SignLogHT3JoinMatch2752.match_one at the digests in the script.
Append _joint to the theorem name. Immediately after ∃ v kk, insert
(AgreeAt u → PairMove hash u v) ∧ and replace FixedSegment by
LiveSegment. Preserve all arguments, cycle counts, return sites,
register restrictions and heap conclusions in each case.

Run the original proof through store and the memory facts. At the
endpoint use LiveSegment.steps run path. To prove the implication,
introduce matched. Use the existing boot proof's tags and inp lines.
Instantiate mk with at43.ptr, w, ptrT, lo, hj (hf for match_one),
room, the finish/start equality from the boot proof, store, fit,
modEq, sides.1, sides.2 and tags. Rewrite inp at saved for the final
field. This delays only a proof about the chosen endpoint. The state,
time and live execution are independent of the agreement premise.

For each fixed theorem unpack the joint witness as v, kk, _, path,
rest and return v, kk, path.fixed, rest. Later, in BootPair, prove

    theorem PairMove.ext {h : Hash} {s v : MachineState}
        (m : PairMove h s v) : ExtendsWrites h s v

Eliminate m and introduce an origin and its BootEvents path. Apply
write then put with the supplied intermediate state, using j < 412
to get j < 824. Creation.pair takes the two memberships and saved.
Made.pair also takes the fit, modulus and tag witnesses. Use the same
saved for both. The two _writes theorems now unpack v, kk, move, path,
rest and return v, kk, (move matched).ext, path, rest. No BootEvents
declaration is referenced from either joint proof.

## Reproduction

Run python3 -I -B docs/reduction/scripts/BootPairShare2752.py with the
frozen SignerBypass2752 directory. Output SHA256
a0f239a747a2e38a76c36a500fb6e4cbd663ed92baf87e04d890bcdd8d2c6f34.
All 92 and 90 lines respectively match. Drop whitespace, line comments
and name-list tokens for 3460 + 3667 B. Neither duplicate is terminal
or bypassed. No header, statement, print, CodeAt.of_take, or downstream
proof credit. Reserve 1800 B for PairMove, ext, scope and prints,
1600 B for two additional joint signatures, and 900 B for adapting the
four projections and endpoint evidence. Deduct the entire 518 B locals.tsv allowance on the fixed side. Keep the boot bodies as the surviving copy. Existing tags and input proof
bodies are relocated. No cycle or time credit for removing repeated
derivations until the actual build.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δs |
|---|---:|---|---|---:|---:|---:|
| 10.9.1 W17.BP | 3 | astra-w17 | BootPairShare2752 two conditional write witnesses, paper | 0 | −2309 | 0 |
