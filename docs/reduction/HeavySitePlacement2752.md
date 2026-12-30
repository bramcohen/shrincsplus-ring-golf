# One placement for both uses of a physical site

For width d an Alternate witness gives an integer z between 0 and
2^d and equality of the residues y−2^d w and 1024+z. Translate by
2^d w and cast z to a natural to get placed. Thus the existing
Target.Realizes formulas for direct, outer, marker and arrival sites
give placed at ages 0, 1, i+2 and 0 by the FromSlot lemmas.

A first marker requires an additional argument since Realizes records
only its owner. Write P for site(j), b for its direction, i for the
marker age, L = 2^i and x for its passing coordinate in [0,L].
When b is true the sibling is 2P and the frame is unreversed.
The physical site is congruent to 2LP + 1024 + x. When b is false
the sibling is 2P+1 and the frame is reversed. Solving

    L(2P+1) − y + L−1 ≡ 1024+x

gives y ≡ 2LP + 1024 + (2L−x) since 2049 = 2·1024+1.
Both coordinates are in [0,2L]. Thus the first site is placed
at age i+1 from j. The Arc and Marker index types give i ≤ 8.

Every ordinary owned request now has one placement relative to its
owner, with span at most nine by Role.window. It supplies both sends
when used as a donor and normalTarget when used as a receiver.
Arrivals only need the receiver statement. A guard is handled by
its separate distant hypothesis.
