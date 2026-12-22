# Physical invoice tables

Run `timeout 180 python3 -B generators/invoice/generate.py OUT` with Python 3.10+
and the Alias29 generator data present. The driver verifies the five original
digests in data/Uniform2754{U,FullPrice,HighSourceOrbitPrices}.sha256 before
copying any outputs.

* owners.py uses the pair-law fields from data/alias_tables/pairlaw.txt and
  the integer cost evaluator to generate the U4, U5 and U6 kernel certificates.
  It reports the first fitting fee near each proposal.
* data/invoice/FullPrice.txt gives k, i and the two proposed early prices.
* data/invoice/HighSourceOrbitPrices.txt gives i, q and the proposed reduced price.

The two price lists are inputs from the original literal tables. The templates
preserve the original defaults and theorem statements, including the hypotheses
needed for the orbit pricing theorem. Digest verification checks reproduction.
The Lean build checks the proofs.
