# Prefix rigidity for the joint estimate

Fix the unlabelled run data of InteriorHistory §1, including the compulsory
decision, token end dates and ordered extra positions. Assume the same-date
separation and nine-turn site coordinates of BandCover (including deletion
of the free slot), first marker injectivity and actual run consistency.
The following establishes the common exclusion part of Seeded.hit under
these conditions. It does not require that the mask determine the names.

## ExitFrame from a single interval

For tape.pos l (t+1) = X, site Z at s and d = s−t−1 in [0,9], the
sufficient condition for BandOrder.ExitFrame tape l t s Z is

    (Z.val : ℤ) − 2^d * X.val ≡ 1024 + z (mod 2049),
    −512 ≤ z ≤ 512 + 2^d.

In the common frame started at max(0,s−9), the target prefix at t+1
is in [0,2^(9−d)−1]. Divergence changes it by ±1. Hence the helper
prefix p is in [−1,2^(9−d)]. The destination coordinate is 1024+v
with v in [0,512]. Subtracting cancels the advanced origin, giving
z = v−2^d p exactly in the required interval. The same frame separates
the site from the target. Use the zero-extended target for date 45.

Here are witnesses (left,origin,x) for ExitFrame, with m=2^d.
For z<0 take (true,X.val−1,−1). The oriented destination is
−(1024+z)−1 ≡ 1024−z. For 0≤z≤512 take (false,X.val,0), giving
1024+z. For z>512 take (false,X.val+1,−1), giving 1024+z−m,
whose lower bound is 1025 since m≤512. In each case x equals
the oriented helper position at age zero. This supplies Ordinary
for non-guard sites without any assumption that the site's root
follows the divergence. A guard gets no deduction.

## Prefix lemma

For U = M.U I c use the injective ordinal rank of the lexicographic
key (s/4, moved, s, tie) with natural division, false first, and tie
the fixed distinct occurrence ordinal within that date. The moved bit
is exactly BandOrder.moved j (4*(s/4)). An arrival has no slot,
including a compulsory one, which is the first site itself. For any
y ∈ U the exclusion set constructed below satisfies

    ∀ z : D.Ext c, agrees U rank y f (D.labs c z) →
      D.labs c z y ∉ E.

If a live extension exists then d ≤ E.card. To see both statements,
define each token's name by its initial label or by f evaluated at
its birth contact. Put C(r) equal to the image of precisely the tokens
active at r. Only use this definition when all their birth contacts
are strictly earlier in rank. A token active at r was born initially
or from an arrival of date < r. The status at r depends solely on
fixed dates. Therefore agrees identifies this image with the actual
centers for every extension, and one live extension certifies its
cardinality. Write a=4*(t/4) for the slot's block start.

* At an extra in block a use C(a) and earlier extras in that block.
  Same-date positions are resolved in list order. An earlier extra
  centers on its following date, so Ordinary.excludes and tie
  distinctness give disjointness and avoidance, hence c+l names.
* For t<j use C(a), since a≤s≤a+4. For t=j use C(a) through
  a+10 and afterwards the image of the entering tokens still active
  at a+4. This subset needs only the same names even though its
  survival test reads fixed later dates. Add earlier first markers
  in chronological tie order. Ordinary.excludes or survivor_excludes
  excludes the chosen center subset from every marker up to this one.
  Marker injectivity gives c+l or at least (c∸e)+l names.
* For t>j use C(a+4). Every birth through date a+3 precedes this
  request, since s≥a+4 or moved is true. In the former case use
  Ordinary.excludes from a+4 through s≤a+12. Otherwise an ending
  token is centered at s or arrived at r in [s,a+3]. Ties separate.
  For r>s the source slot is within three turns of r, so the common
  frame gives Framed.distinct. This also proves the crossing condition
  for prescriptions, for every unmoved site crossed. Consequently
  last records read from the prefix agree with chronological ones.
* For guards use ∅. In particular this argument does not apply the
  alternate-coordinate bound to guard offsets.

This resolves the prefix quantifier for exclusions. The transition
surcharge, extraction of the fixed data and the staged row comparison
remain separate obligations. Without the move even a D at t=8 with
j=1 precedes an extra at 11 whose name enters C(12).

Run python3 -I -B docs/reduction/scripts/JointPrefix2752.py from the
checkout. The accompanying SHA256 covers stdout. The audit covers
11,273 interval cases and 8,073 site timings including 214,016
possible extra dependencies, of which 3,815 require the move for
a tied or future arrival. It includes unused dates and tests only
the arithmetic above.
