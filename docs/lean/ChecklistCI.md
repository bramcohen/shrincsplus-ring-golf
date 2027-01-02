# Checklist evidence workflow

Pull requests changing docs/lean/checklist.toml run the dependency lint,
recorded-name check and census. The checkout includes Git history so the
name check can inspect recorded revisions. A missing revision or spelling
mismatch fails the check, including existing discrepancies. Review the
output before correcting any name. A source match alone gives no build credit.

The census compares the proposed checklist with the pull request base
and writes the result to the job summary. Each check runs even if an
earlier check fails, unless the run is cancelled. The workflow requests
only read access and does not update the checklist.
