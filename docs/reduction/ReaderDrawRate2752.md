# Interior draw source transcription check

At 13f413ef6ba12dc49dc24db38ebb663e63512f39 use the three declarations
in InteriorDrawRate2752 at a15d4ebb85b37d2363c2913885300f5e8a99337a.
Both numeric loops continue through k=10. At k=11 the left side is
30670848 and the right sides are 31850496 at rate 24 and 26542080
at rate 23. The latter continues until k=12 when the demand is
exhausted. This witnesses a distinction in numeric inputs only.

For each fixed draw, onTape receives the existing placement and
menuAt specialized at the rate on that draw. Its facts follow from
tapeFacts with completeAtLoad. The length projection reduces to
clipped at failureDate.val, which unfolds to deepDate. Consequently
menuExact supplies the same witness, legality and equality directly.
The source takes one rate function before the recipe runs. There is
no claim here that a particular physical rate or source check exists.
Consumer changes are separate.
