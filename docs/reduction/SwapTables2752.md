# Warm policy, code sections and search levels

Apply these three checkpoints in order after the second load group.
Use d567274d44 for the original literals.

## Warm policy

WarmPolicyData2752 at fe02e3c46 reuses the installed stream codec.
It supplies definitions only. The separate consumer WarmPolicy2752
retains, among other results,

```lean
theorem decode_pair (w r : Nat) :
    (w.testBit (index r) = true ↔ code w r % 2 = 1) ∧
    ((w >>> 1).testBit (index r) = true ↔ code w r / 2 = 1)
```

Shift by index r and reduce modulo four. The low bit is the
first remainder modulo two. Dividing by two selects the next bit,
equivalently shifting the original word once more before testing.
The unchanged expansion is applied after restoring the original
integers. Replaying the generator recovered 312 planes of 13 bytes,
747 one-byte widths, and 7822 bytes for 747 inputs by little-endian
decoding. Reproduced source SHA-256 is
9873b2dfff3bd6f3d1c557d6df87df9e0ce60ccbba3f7a506a2fdcf7f1c5b2bb.

## Sections

Use cab824e21. Each word has value below 2^32. Induction on the
list shows the repacked number has the first word as its residue
and the packed tail as its quotient by 2^32. Thus unpacking the
known count gives the list back. For example

```lean
theorem keygenCode : Keygen.image.code = unpack 32 1357 packedKeygen
```

Dividing by 2^(32*offset) removes the prefix and taking the residue
modulo 2^(32*length) keeps the window. Compared all three packed
integers with the image inputs and checked all 82 slice values
against the old constants. Retain all 122 statements including
the sectionAt applications. Recheck all four direct callers.

## Search

Take Uniform2754V4 through V6 and SearchProposal2752 at 676b41292.
Retain all 18 statements, including this one in Uniform2754.U4.

```lean
theorem lev3 : lev 18446798701602677395 8 616 owners owners v3 = true ∧
    1183 < (full 200 v3).length
```

Induct from the owners through the levels in dependency order.
Each next bound takes the preceding certified bound twice with
the actual expanded list. The Boolean test and strict length bound
are rechecked together by kernel decision. The root and fee checks
are unchanged. Replaying the generator matched 1104 owner entries
and 8030 level entries including 240 seeds. Sorted output digest
with NUL-delimited filenames and contents is
4dbb07c2eb10c2ecaefa10ca0d731820560e4fa85878092850b6bf5482343c06.

## Isolated S13 on int3

Use d567274d446ca8cf5e1454e2cc4c305627e170eb as parent.
Apply the argument above only to the WarmPolicyData2752 group.
The reference change is 180a637ed. Keep unrelated suppliers at
the parent revision. Probe the 5 roots of the 41-root
inventory whose original imports reach the replaced files.
Count each helper once in the union. No timing credit is assumed.

This isolated branch needs ImageStreamCodec2752 from e9a856d60.
Charge its 2640 bytes here. Share that charge once on a combined
branch. The decoder is unchanged and the generator can check the
selected stream separately. Retain the original caller statements.
