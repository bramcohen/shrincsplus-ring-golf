# Interior suffix flag comparison

For W21.126 use the four statements adv_le through flag_le in
InteriorSuffixRound2752 at 8c73b3cf7, with the relations and read_le
and vec_at from 66a652ce3. The following checks use the two actual
fold definitions in InteriorBandTargets and InteriorBandValue.

* Read the left vectors with empty defaults and then the right vectors
  with the respective left defaults. Extend PairLE on arbitrary row
  accumulators by one entry. In both coordinates the a,b,t terms use
  the matching coordinate, while the x,y,z terms always use coordinate
  one. Each comparison follows by casting the natural addition,
  multiplication and maximum and using nonnegative weights. Induction
  on the row and then mapping over the shared operator give adv_le.
* For x ≤ n and positive d, write n+d−1 as d times the quotient plus a
  remainder below d. Thus n ≤ d times the quotient. Cast and divide
  to get x/d ≤ cdiv n d. When d is zero both results vanish. Map the
  two comparisons over the paired vectors to obtain scale_le.
* In mix_le induct on paired keyed lists with arbitrary related
  accumulators. The equal head keys select the same natural weight
  even outside the mixing row. Apply vec_at at c in each coordinate.
* In flag_le concatenate the paired advances of carried changes and
  local operators in their original order, retaining repeated keys.
  On the first date prepend key zero with the plain advance and apply
  mix_le to the common indexed rows followed by scale_le at d*f.
  Changes are empty. Otherwise scale both plain and extra vectors by
  d with keys unchanged. This proves both projections together.
