# First marker prefix on the physical tape (6.2.2.11)

For first slot t in block [u,u+4), the marker frame origin
is Sibling at t. At age i≤8, let m=2^i. Translate the signed
coordinate as in JointMarkerFrame. The actual marker site at
s=t+1+i is congruent to 2m times the target at t plus
1024+m(1−b)+z, where 0≤z≤m and b is the target turn at t.
Thus the offset is in [0,2m]. Since s−t≤9 apply liftCoordinate
to obtain Ordinary. The reverse bit is immaterial.

Use a common frame for all markers with distinct (age,coordinate)
pairs. For an earlier marker label to visit the current marker
site at the current date would make it a witness to both pairs.
Indeed atSite reads only that site. By oneMark the pairs would
coincide. This proves the freshness condition of first_exclusion,
which requires more than inequality of the two chosen labels.
Also injectiveMarks gives cardinality of the image of all
earlier markers. Apply first_exclusion with the actual entering
center set and exits, using staysThrough for the survivors.
The exclusion count is the number of earlier markers plus
the entering size through u+10 and the entering size minus
the exit bound afterwards. Large markers have ages below six,
small markers have ages six to eight and distinct tuple entries,
so the combined coordinate map is injective.
