# Derive the signer payload from its field layout

Keep the 7964 instruction words and the byte interface of SignImage2752
at fea56dd20. In Alias29.U2752.Signer.Payload use the following
construction, importing Alias29Alphabet and Mathlib.Tactic.Eval.

```lean
def pack (w : Nat) (xs : List Nat) : Nat :=
  xs.foldr (fun x a => x + (a <<< w)) 0
def parts : List Nat := eval% ((List.range 160).map fun i =>
  (raw >>> (2048*i)) % 2^2048)
```

Here raw is the sum of six little-endian fields. Place a field at
byte offset o by shifting it left by 8o bits. The public interface
in Signer remains

```lean
def payload : List (BitVec 8) := blocks 8 256 Payload.parts
theorem data_length : image.data.length = 40960
```

* At zero pack 5265 words of 32 bits, word i equal to
  128(i mod 39) + 79872 floor(i/39). End at 21060.
* At 0x5300 pack seven 256-bit rows. In each row pack the reversed
  moduli in 16-bit fields. The rows are the four slices [4,12),
  [12,21), [21,29), [29,36) of profile zero, with a trailing zero
  added to the last slice before reversal, then the initial 4,5,6
  moduli of profiles 0,1,3. Each fits in nine fields. End at 21472.
* At 0x5400 enumerate i below 25, first (i,j) for j below i, then
  (j,i) for j through i. Take the first 616 pairs as 16-bit fields
  with first component low. End at 22736.
* At 0x6000 concatenate the existing top, second, middle, last,
  guard alphabet constants at relative offsets 0,510,1020,3910,7960.
  Their lengths are 510,510,2890,4050,510 bytes. End at 33046.
* At 0x9c70 write eight 64-bit values from data_image. End at 40112.
* At 0x9d38 write 4 sevens, 4 sixes, 24 eights, 12 sevens, 11 and 13
  as bytes. End at 40294.

By induction on the list, pack of w-bit values has low digit the
head and quotient by 2^w the packed tail. All six fields fit and
have disjoint byte ranges. The sum therefore reads the designated
byte in each range and zero elsewhere. For j < 40960 take i = j/256
and r = j mod 256. Extracting byte r from part i is extraction at
bit 2048i+8r = 8j of raw, since 8r+8 ≤ 2048. Thus the original
blocks function returns the same bytes in the same order. Check
the count with blocks_length and reduction. The instruction body
and code_length are unchanged.

Retain the existing generator byte checks and compare the expression
against every original block before removing literal data. Expected
payload SHA256 is
`e7bd7fd10419f30a8eaf81206573ab6ff5a2d9e343ee070a1e657e538db42e6b`.
Keep a separate equivalence check for the proposal since the length
theorem alone cannot establish byte equality.
