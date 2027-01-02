# Sign presence and agreement without a row index (R.12.2)

Use ReaderDeskCases2752 with s : ReturnChoice.Source V, D, a receipt
rule and a possibly absent installed lookup l. Define Candidate s D
rule l z by existence of q, v, n, r with l = some q, Reached D v n z,
q = issuedKey v n z, r.At s v n q z, Traced r and rule v n z r.
Let out be l.bind fun q => (s.reachedTableBy D rule q).bind
fun row => row.pack q. Use ordinaryReply with the catalog equality
to identify this as the desired value of a paid sign. The posterior
lookup enters only the visible key.

First prove that a hit at q has a candidate for some q (the lookup
value) whose signature is packed by that selected row. Unpack
reachedHitBy and use Matches.project on the actual hit. Consequently
out = some z implies Candidate at z by injectivity. Conversely a
candidate gives a hit via Reached.lookupBy after substituting q,
then a possibly different selected witness by the first result.
So out = none iff there is no candidate. If candidates are unique
within a copy at that lookup, out = some z iff Candidate at z.

Compare two occurrences, even with different sources, rules and
installed lookups. A sufficient test for equal optional outputs is
equivalent nonemptiness of their candidate sets and agreement of
every candidate on one side with every candidate on the other.
For two absent outputs equality is immediate. A mixed pair contradicts
equivalent nonemptiness, and two present outputs are candidates.
Conversely equal outputs imply equivalent nonemptiness, and if each
side has unique candidates then every pair agrees by the previous
paragraph. Applying this comparison to pairs of signs with equal
tag, annotated history, message and posterior lookup gives exactly
the P test under within-copy uniqueness. Without uniqueness the
sufficient direction and detection of mixed presence still hold.
These implications do not supply cross-copy consistency.
