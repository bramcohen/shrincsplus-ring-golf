# The selected owner heap path

Write D = top (owner K)+1, R = rowIndex, and N(m) = 2^(D−m)+R/2^m.
Here R < 2^D, D is 4, 5 or 6, and h.count = 2^D.
At the highest bit m=D−1 the observed pair belongs to rows 2 and 3
by OwnerView. The chosen member therefore has row N(m). For m<D−1,
the pair at m consists of the children of the chosen member at m+1
by observed_next. Its two rows are 2*N(m+1) and 2*N(m+1)+1 since
the parent belongs to an internal row. The test of bit m selects
the second precisely when R/2^m is odd, and

    N(m) = 2*N(m+1) + (R/2^m)%2.

This proves the pair occupancy and chosen row by induction on D−1−m.
At each step N(m) lies in [2^(D−m),2^(D−m+1)). At zero it equals
h.count+R. Hence the owner index in the tip entry is R.

For each m<D−1, the parent N(m+1) has installed header
mergeHeader 6 0 (R/2^(m+1)) m. Verify the header only on legal offsets
within the row band for each of the four profiles and five possible
levels. The offset has bound 2^(D−m−1). The same bounded table gives
rowKey at N(m+1), namely the wire modulus at m. From the tip up these
are 256, followed by zero, one or two copies of 16, then 512,512,128.
At m=D−1 the root comparison uses 128 directly.

For the parent equation apply Origins.inner at N(m+1). Its children
are the observed pair. The current payload and physical sibling pack
back to the same ordered pair, by testing the identical bit in
LoadedPath.direction and chosen. The ticket position equals location
by the four coordinates of Retained.place. For the comparison at m
use the equal stamps of those children. Their StoredTag proofs come
from Origins.tipRead at m=0 and Origins.inner elsewhere, since both
rows divide by two to N(m+1). At the highest bit apply the equal
root keys of OwnerView to the packed words. Their low seven bits
determine the required residue, and Origins.inner supplies the parent
reply for each. These are exactly ring and ownerCompared of WriteTable.
The cache-to-ring endpoint and unary equations are separate.
