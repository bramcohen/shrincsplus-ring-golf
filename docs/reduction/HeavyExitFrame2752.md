# From physical exits to the short-lag charge

Use the notation of RetainedContact §4. At release time f assume
(src + 1) ≡ site(f) + x modulo 2049 with x ≤ 2. This includes
the first differing step of a central run, since the two step bits
are opposite. For an immediate near exit one must supply the same
displacement at its recorded time.

For a nonzero excess at time s put v = s − f. Support gives
f < s and v ≤ 10. At an ordinary head write the destination as
site(a) 2^g + 1024 + y modulo 2049, a + g = s, y ≤ 2^g, g ≤ 9.
Assume v ≤ 9 and construct Leg.exitFrame.

* If a ≤ f take base = site(a) 2^(f−a). The release offset is
  bitWord(a,f−a) + x ≤ 2^(9−v) + 1. The destination offset is
  1024 + y ≤ 1536.
* If f < a take base = site(f). The release offset x is at most
  2^(9−v) + 1. The destination offset is 1024 + bitWord(f,a−f)
  2^g + y ≤ 1024 + 2^v ≤ 1536.

Both contradict exit_miss. Thus ordinary excess needs v = 10.
At a distant guard the shift from f gives the v-bit word followed
by an offset in [512,1537]. With x ≤ 2, guard_exit rules out v ≤ 8.
Therefore exit_sum can charge the union of eligible release names
once, at 1/2048 ordinarily or 3/2048 at a guard. Count the union
across both guard lags, using the block exit total only once.
