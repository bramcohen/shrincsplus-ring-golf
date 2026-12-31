# W19.49 Unmarked theorem generation as an extension of W19.37

Use the same command implementation as the marked bodies with group
zero added. For group indices 0 through 5 take (b,s) in order
(0,4), (1,3), (1,2), (1,1), (2,0), (8,0). Use d = 0,2 except
that group zero takes only 2. Generate in lexicographic order

    1 ≤ k ≤ 6, 0 ≤ a, 0 ≤ c, k+a+c ≤ 6
    s ≥ 2 → a = 0
    b = 0 → c = 0
    d = 0 → a+c > 0.

For each fixed prefix the simplex contains 56 triples by subtracting
one from k and adding a slack coordinate to make the total five.
Fixing a to zero leaves 21, fixing both a and c leaves six.
The d = 0 exclusion removes exactly six when applicable. Thus there
are 6 + 2(15+21) + 3(50+56) = 396 keys. Chunk each prefix separately
in sevens, yielding 1 + 2(3+3) + 3(8+8) = 61 declarations. The suffix
is the group, d, then the two-digit zero-based chunk number. Use the
right-associated conjunction of code b s d k a c = (v : Int) and
the original decide +kernel proof. Keep the existing axiom prints.

Run scripts/ReaderEvalForms2752.py with the S sizes.tsv input specified
in ReaderEvalProjection2752.md. The pilot computes v by the signed
mixed differences and direct power products of that note, then compares
every theorem body at 315d20a4c byte for byte. The imported pilot reads
reference data for checks only. Combined SHA256 in generation order is
bbb64210f5d055451bb223913d7b1b6b691f45576968fd8a83d0723b37e9ad43.

Of 901,219 B exclude 886,473 B of literals already targeted by W21.51.
Only consider this incremental cut with a shared generator. Reserve
8,746 B for extension code, invocations and overlap with shorter names
and spacing. Estimate −6,000 B, +2 CPU s at 5 ms per generated equation
excluding value computation already priced by W21.51, and 0 μG. Take
no credit for headers, the downstream cache or changed kernel work.
Check residual bytes against actual combined source, kernel time,
peak memory and printed axioms before adoption.
