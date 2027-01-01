# The fixed verifier salt layout

Trade flag L, spend 0 μG, estimated 10353 B saved in S, zero
seconds credited, medium proof risk. The ledger S sizes.tsv at
SHA256 430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13
contains exactly six names matching Reader or Coupled. SaltReader,
SaltReaderCode, SaltReaderField, SaltReaderLimb and SaltReaderSplit
have 4346, 3387, 6022, 3980 and 3882 B. Leave the remaining 3356 B
transport module unchanged. In particular the Receipt, F, G and
W proposals in ReaderMeasureBudget have no direct credit in S.

Replace the five-file 21617 B generic extraction proof by a
9216 B allowance for one fixed layout and caller updates. Deduct
another 2048 B for possible shared scope and bundling overlap.
Use this only once with signer and verifier estimates. Charge
any excess overlap or implementation cost separately. Consolidation
avoids four processes before bundling. The change from 344 address
checks to two may also save kernel time. No speedup assumed.

## Statement

Use the namespace and opens of SaltReader at 57d173a97. Keep
Code, Run with trans, next and input, first, Done, and the
polymorphic salt formula. Replace the program expression
code 0 64 64 28 everywhere by fixedCode. Use the following
specialization of initial and omit the three numeric arguments
in clients.

```lean
def fixedCode : Code :=
  [0x40000413, 0xc5840413, 0x00043e03, 0x000e5e13,
   0x024e1e13, 0x024e5e13, 0x000e0493,
   0x40000413, 0xc5040413, 0x00043e03, 0x000e5e13,
   0x000e1e13, 0x000e5e13, 0x000e0413]

theorem initial {im : Image} (kg sg : Image) (input : Input size .verify)
    (fits : im.byteSize < MAX_PROGRAM_BYTES) {suffix : Code}
    (hc : CodeAt im 0x1000#64 (fixedCode ++ suffix)) :
    ∃ t, Done im (initialState (submission kg sg im) .verify input) t
        fixedCode (salt input.2.2 0 64 64 28) ∧ CodeAt im t.pc suffix
```

At migration compare fixedCode = code 0 64 64 28 by reflexivity
with the old definitions present. highCode has first width zero
and reduces to field 64 28. lowCode has second width zero and
reduces to field 0 64. Both loads fit their own word, with right
shift zero. The two clip amounts are 36 and zero. The two final
copies go first to x9 and then x8. This derives the displayed
literal list and preserves the exact verifier image. Check the
image prefix at the existing CodeAt sites in the final submission.
A digest of the words would not prove that equation.

## Direct two-load proof

Start with any s satisfying readBuffer s 80 2752 = z and code at
s.pc. Prove existence of the endpoint with Done. For the two
occurrences take respectively (pos,n) = (64,28) and (0,64).

1. Use two Steps.step constructors with the first two fetches at
   the current state and its ADDI successor. Each decode is closed.
   In both cases the first result in x8 is 1024. The signed
   displacements are 3160−4096 and 3152−4096, giving 88 and 80,
   exactly addr 1 and addr 0. Verify these two closed equalities
   directly. Neither instruction changes memory or x9.
2. At this state v take the next two fetches from the same CodeAt
   using tail. Apply PathMemory.one_word with the displayed pos,n.
   The three bounds reduce to closed arithmetic. Both instructions
   decode by reduction to LD at offset zero and SRLI by zero.
   Compose its value equality with read_eq at v using the preserved
   input. This yields the low n bits of x28 equal to the extraction
   at pos. The two instructions leave x9 unchanged by reduction.
3. Apply three Steps.step constructors for SLLI and SRLI by 64−n
   followed by the copying ADDI. For a bit i below 64, the two
   shifts return the original bit exactly when i < n and false
   otherwise, by getLsbD_ushiftRight and getLsbD_shiftLeft.
   Thus the copied value is the extraction zero-extended to 64.
   Use BitVec.add_zero for the copy. Neither shift changes x9.
   During the second group the copy also preserves x9.
4. For each group memory is unchanged by reduction and the PC
   advances by 28 by associativity of bitvector addition. Use
   Run.next and Run.input after the first group, then Run.trans.
   Write L and H for the unsigned 64- and 28-bit extractions.
   The concatenation has value H · 2^64 + L below 2^92.
   ZMod.val_natCast therefore leaves it unchanged. Its remainder
   modulo 2^64 is L and quotient is H by L < 2^64. These give
   Done.lo and Done.hi with the second group's preservation of x9.

Finally use loaded as in the original initial. Transport hc by
the initial PC equation and project the signature by congrArg
on loaded.inputs. Apply the two-load proof to first of the
transported CodeAt and recover the suffix by Run.next.
VerifierPositionLoaded, ReaderPassingStart2752, VerifierImage2752,
VerifierImageCode and the SignLogCapIssue consumers use exactly
this split. Keep all 14 steps, the 56-byte PC increment and full
memory frame. Generic arbitrary offsets and example programs
can stay in the development tree outside the fixed proof closure.
This paper proposal still needs the declaration and caller checks.
