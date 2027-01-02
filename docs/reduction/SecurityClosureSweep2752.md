# Security certificate import sweep

Run `python3 tools/replay_notes.py SecurityClosureSweep2752` with commit
`87924eee01dd9416a1625140ab46e374455db805` available. The script reads
Git objects directly and parses headers with the repository build tool.
Each count includes the root and counts each source once across the roots
visited so far.

| Root added | Measured cumulative local modules |
| --- | ---: |
| SecurityClose2752 | 7,840 |
| Uniform2752CertificateReduced | 14,620 |
| SignLogCompleteAssembly2752 | 14,621 |

The same traversal measures 27,894 local imports. The first root contains
`images2752_security`. The other roots extend the check to the certificate
inputs and signing assembly. The graph alone establishes no security claim.

## Planning VM checks

The optional command below needs a local copy of the queue records. It
reads the records without changing the queue. Its output varies as jobs finish.

```sh
python3 -I -B docs/reduction/scripts/SecurityClosureSweep2752.py --queue "$QUEUE"
```

A matching module must have the same source SHA-256 in a completed job and
must be cached, belong to a passing job, or have a successful module log.
The script checks the local project dependencies in topological order
against that same manifest. The queue supplies the pinned ShrincsGolf
libraries separately. This filter prioritizes probes. It cannot verify a
cache entry or establish the outcome of a fresh build.

Failure records are matched using both module name and Git blob. Their
counts are the number of distinct direct importers in the union above.
An error record can be stale, so inspect the module log before claiming a
source repair. In particular a corrupt imported object is a separate issue.
The plan sets aside those records, the known sieve timeouts and the two
SidesFastDP memory failures, along with their transitive callers.
It selects unverified modules having no unverified importer within the
remaining set. Every other unverified module in this set is reachable
from a selected one because the graph is finite and acyclic. Probe lines
contain at most six targets each. A module skipped because its import
failed remains unverified.

## After the literal table repair

Supply `--revision 17bcf6624d93cbfc9878737281ee295f191e1374` to measure the
next integration commit. The same traversal gives 7,840, 14,606 and 14,607
cumulative modules, with 27,856 local imports. This version has retired
Data5Rows and the block modules. The sieve inputs are eligible for probing
again. The first three groups selected on the preceding revision have no
dependency on any of the changed tables.
