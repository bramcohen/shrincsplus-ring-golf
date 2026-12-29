# Reading the rear table by row size

The direct checks of the [listed rows](RetainListedRear2752.md) reached
the memory limit on the production imports. Group the target keys by
shift, limit, mask, flag and row size. At load six the generated cards
and the first example contain 5,706 distinct keys but only 420 such
groups. In every requested key both coefficient indices are at most
the row size. The maximum bit lengths of the sums of the **requested**
coefficients for sizes zero through six are 1, 43, 93, 141, 191, 238
and 287. These are estimates for choosing a base. The check must
bound the sum of **all** coefficients, including unrequested ones.

Use the natural stream of `BatchMenu` with degree limit equal to the
row size $n$. Write $P$ for the stream at size $n$ and choose
$R=2^{64n+32}$. By the representation theorem, $P(1)$ sums the
nonnegative coefficients. If $P(1)<R$, every coefficient fits in a
base-$R$ digit. By `BatchMenu.read` the ticket at indices $a,j$ is
the digit of $P(R)$ at $a(n+1)+j$. The theorem applies to unshifted
and shifted programs with their respective representation proofs.
Reuse the two evaluations across all entries of that row size.
Replace the first-position search and the slot list as in the listed
rows proof before reducing the closed arithmetic.

To check a finite card list, map each key to a pair consisting of
the index and fit checks and the extracted digit. Equality of this
list with the map pairing true with the claimed entries implies
entrywise correctness by induction on the list. At each head, the
true checks justify the digit identity, and the second projection
supplies its claimed value. The tail follows by the same induction.
