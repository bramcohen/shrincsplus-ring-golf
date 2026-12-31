# Marker coordinates with either orientation (6.2.2.11)

Write X for the target site at t, b,c for the next two target
bits and m = 2^i. A physical marker of age i ≤ 7 has site Y
at s=t+2+i and coordinate 1024+x with 0 ≤ x ≤ m in the
frame of outer at t. The outer site is 4X+3(1−b) modulo 2049.
Undoing reflection replaces x by m−x because 2049−1024=1025.
Thus in either orientation

    Y ≡ 4mX + 1024 + 3m(1−b) + z,  0 ≤ z ≤ m.

In particular the offset beyond 1024 lies in [0,4m] and
4m ≤ 512. The target at s is 4mX+m(2b+c)+p for 0 ≤ p < m,
so it cannot coincide with Y. The arrival coordinate beyond
1024 is m(2b+c)+p+d for bit d at s. If b=0 this is at most
2m whereas the marker is at least 3m. If b=1 it is at least
2m whereas the marker is at most m. The strict gap is below
2049 and hence persists modulo 2049. This proves the tie test
for crossingSlot, with no condition on the unused bits.

For s beyond the block boundary translate the coordinate to
a = s−9 ≤ t. The prefix from a to t adds 4m times an integer
in [0,2^(t−a)−1], so the offset is at most 2^(s−a) ≤ 512.
Use ordinaryInterval and then Ordinary.excludes from the block
end. The target position at t+2 used in this calculation is on
the actual path. If an application instead extends the target
with a zero at 44, a comparison at the altered position must be
supplied separately.
