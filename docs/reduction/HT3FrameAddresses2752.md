# HT3 initialization and readback

Keep HT3FrameInstall2752.zero and HT3FrameRead2752.pointers unchanged
at their interfaces. Both quantify over i : Fin 824. Write j = i.val.

* w (modulus j) = 0 ↔ 412 ≤ j. At 412 or above this follows from
  the definition. Below 412 split the tests in Uniform2752.Top.row.
  The possible literal moduli are 524288, 256, 128, 56, 32, 16 and 1.
  Each has a nonzero representation in 64 bits.
* The parent address is 0x92000 + 64 times floor(j/2). Shift right
  one bit on w j computes this quotient. Shifting the result left six
  bits gives the offset. The child offset is 128 times j by shifting
  left seven, which equals 64 times (2*j). Both sums are below 2^64
  even for the unused child addresses at leaf indices.
* For j ≥ 412 the leaf address is w (0x80000 + 72*leafNo j).
  Through 511 the word computation adds negative 100. Since j ≥ 412,
  its natural value after modular reduction is j−100. Starting at 512,
  j < 824 < 1024 gives log2 j = 9 so the subtracted origin is 512.
  This leaves j−512. In either case scaling and adding the base fit
  in 64 bits.

Together the existing finite checks cost 2.03 s of type checking in
a standalone file with sampled peak memory 659 MB.
