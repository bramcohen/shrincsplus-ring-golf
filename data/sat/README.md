# Inputs for the direct late census

These archives and terminal CSVs are the inputs read by the census Lean
source generator. The tracked Lean files use the catalog-based invoice.
Regenerate them from the repository root with:

```sh
python3 -B generators/Uniform2754SatPool.py /tmp/late-census --through 28
python3 -B generators/sat/full.py /tmp/late-census --data data/sat --terminals data/sat
```

The second command checks every output against
`generators/sat/outputs.sha256`. The proposal and export tools in
`generators/sat` explain how to regenerate these inputs.
