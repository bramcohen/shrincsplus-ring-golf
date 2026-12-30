# Support cutoff for visited normal sites

For any physical path starting below u, its representative at time
a is less than u·2^a. Indeed the unreduced value is its initial
representative times 2^a plus a word strictly below 2^a, and
reduction cannot increase it.

Suppose a normal site at s = a+h has position
w(a)·2^h + 1024 + x modulo 2049 with x ≤ 2^h.
If u·2^s ≤ 1024 then w(a)·2^h + x ≤ u·2^s. The position is thus
between 1024 and 2048 inclusive and does not wrap. A helper at
time s has representative strictly below 1024, contradiction.
This proves the live condition from every actual visit, even at
the threshold. Apply it to D, O and A using the placed lemmas.
For O the other parent of the outer child has the stated residue
after reducing the sibling and adding 1024 and its bit. This also
justifies keeping only supported singleton positions in the menu.
Guards are already live by their date.
