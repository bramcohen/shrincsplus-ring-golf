# Normalized HT2 entry at 2752

The HT3 divider and walk lie in the instruction interval [0x151c, 0x1c88).
The three HT2 stops lie outside it. Restrict the code image to this interval
and apply the existing framed HT3 walk. Every step on the slice transfers to
the signer without encountering a stop. The walk takes at most 5523 steps.

The normalized decoder leaves the saved tree and the count cells untouched.
The HT3 output preserves the count cells as well as the caller frame. Its
label supplies the HT2 target, unlike the explicit installation for HT1
and HT0. The remaining hypothesis is ordered search from this request.

The check reads the packed signer words and compares the entire HT3 walk,
including the last jump, with SignHT3Select.
