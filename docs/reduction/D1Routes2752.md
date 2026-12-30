# Route choice for the D1 schedule at 2,752

At fixed load q, date t and common area cap function, use
C = {0,28,32,36,40,44}. Each code is decoded with routeOf. Code 0
always denotes path and a rejected cut has exactly the same value
as path. The cut bands end at t = 14,18,22,23,30 respectively.
Indeed the two lag tests reduce to t+14 ≤ b, and b = 40 also
has the t ≤ 23 test. The two decoders agree by routeOf_eq.

There is no need to store route tables. Minimize a nonnegative
rational score on C and choose a minimizer. This finite minimum
also dominates any natural-number code because every code outside
C decodes to path. Use two kinds of score.

* At (L,c,h) use dotOf at exactLevel for that decoded route.
* At L use capDot on the schedule whose area route is constant
  at that code. The tilt, evaluation point, base and price are
  independent of the other route choices.

Assemble all these choices into one Routes for each q,t. Each field
lands in C. Each decoded cut is permitted, and the path fallback
is included in the comparison. Every forest level and every area
length thus costs at most what any separate comparison code predicts.
For the marker sum, apply monotonicity of the list sum at each
index of Fin (Secondary.height t L). For the area field simply
substitute the chosen code at L in the constant-code schedule.
Both comparisons are simultaneous for every width and minimum age.
There is no numerical loss compared with any table of comparison
codes, including codes supplied one at a time by a later rate proof.
No evaluation of a physical rate is needed to establish the choices.

Take the least natural code attaining the minimum. It exists
because every code outside the six-element set decodes to path.
An invalid positive minimizer ties with zero, contradicting leastness. The same function, with the same tie rule,
serves every consumer. A comparison against some cheaper-to-check code is only
an upper bound on that function's score.

For integration, replacing the routes of a CellCheckHatAt with this
function preserves its pick, words, marker and area upper bounds.
The fit, forest, area and final integer comparison read the explicit
switch, catalog prices and supplied words, none of which depend on
the route fields. The only consumers that inspect those fields are
the MarkerWords and capDot comparisons. For a certificate at an
arbitrary old Routes, use the old marker and area comparisons as
upper bounds for the corresponding minima. This yields a cell
with one prescribed Routes value in all fields, without assuming
the original choices agree on ties.
