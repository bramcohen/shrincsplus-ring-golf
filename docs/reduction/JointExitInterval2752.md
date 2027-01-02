# Exit frame in a common origin (prefix claim)

Let s be the contact date, a = s−9 (natural subtraction), and B
the integer representative of target a. Assume the helper tape
and target both follow binary children and that

    same (size (s-a)*B + (1024+v)) Z,    0 ≤ v ≤ 512.

Then Ordinary tape target s Z. At s the target has offset w in
[0,size(s-a)), hence strictly below 512. These offsets differ by
a positive number less than 2049, proving separation.

For t < s ≤ t+10 put u=t+1 and d=s−u. Then a≤u. The target offset
at u is in [0,size(u-a)). If positions agree at t, the helper
position X at u differs from the target by a difference of bits
modulo 2049. Thus X has representative size(u-a)*B+p with
−1 ≤ p ≤ size(u-a). This also works if the bits agree. Multiply
the congruence by size d and subtract it from the display above.
Since size d * size(u-a) = size(s-a) ≤ 512, the result is

    same (1024+z) (Z-size d*X),   z=v-size d*p,
    −512 ≤ z ≤ 512+size d.

Use the three explicit witnesses of JointPrefix2752 at 030cb3965f.
The interval covers all d ≤ 9, including d=0. The target-following
hypothesis must include the last turn if s=45. This lemma does
not assert that every slot has the required coordinate.
