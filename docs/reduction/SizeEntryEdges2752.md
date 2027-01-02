# Where the reduced certificate grew

Measured by `python3 -IB docs/reduction/scripts/size_entry_edges_2752.py growth.tsv`.
The optional tab-separated output lists every added module, its entry edge
and its raw UTF-8 bytes. To extract the complete list without an output file
in this checkout, pass an absolute scratch path.

Compare `SignLogCompleteAssembly2752` at
`d0ca06802b07280b18ce766a646182f8749ce02b` with
`Uniform2752CertificateReduced` at
`d18d47357077370a020087c78821087c92325d07`. Git blob sizes and
`build.header_imports` give 10,866 → 15,435 present local modules
and 48,015,899 → 77,223,760 raw bytes excluding vendored ShrincsGolf.
All old paths remain. The 4,569 additions weigh 29,206,286 bytes.
Changes to retained paths account for the remaining 1,575 bytes.
The packer merges modules. RT-06's 682 entries already meet the file
gate on the earlier measured certificate tip.

Walk in source import order, depth first. Assign each new path once,
at the first edge leaving the Uniform2752Certificate family. For the
exclusive column remove just that edge and walk again from the root.
These are measured raw bytes lost in a graph experiment. Removing a
required proof invalidates the certificate. No packed saving is claimed.

| Importer suffix → provider | Added paths | Assigned B | Exclusive paths | Exclusive B | Direct use and feasibility |
|---|---:|---:|---:|---:|---|
| 2752 → Uniform2752LatePort | 1,679 | 12,351,130 | 967 | 9,679,971 | lateSum2752 needs a replacement proof of the late bound. |
| 2752 → Uniform2752HeavyInputs2752 | 1,359 | 10,453,641 | 1,165 | 9,834,055 | LargePort.heavyInputs_closed needs four evidence fields. |
| Low → SourceLowBridge2752 | 989 | 3,535,222 | 1 | 1,374 | Inline finalCertificate_of_rows, low_rows_of_final and low_terminal_of_final. Shared load imports remain. |
| Joint → Uniform2752InteriorPairBridge2752 | 245 | 1,751,649 | 245 | 1,751,649 | fastJointKernel occurs in the input types. exactSum_le_of_pairBound also needed. A narrower interface must still construct the kernel. |
| 2752 → SignLogCapTotalTermination2752 | 190 | 630,820 | 0 | 0 | termination_of_walk also reachable through Walk. |
| Walk → SignLogCapWalkEdgePair2752 | 33 | 160,710 | 29 | 148,011 | Both edge_pair_deep and edge_pair_indexed are used. Need both cases. |
| Walk → SignLogCapWalkEdgeRoot2752 | 10 | 85,173 | 3 | 38,300 | edge_fresh, edge_pending and edge_back_root. No single-lemma cut. |
| Walk → SignLogCapWalkInit2752 | 19 | 71,926 | 1 | 4,968 | LivePlus and live_at_initial_and_budget_hook. Moving both only shifts their text. |
| Price → SignLogCapMomentLift2752 | 4 | 69,395 | 4 | 69,395 | sign_price_of_msg_traces. A narrower proof must include the trace lifting. |
| Price → SignLogCapMomentSetup2752 | 5 | 21,800 | 0 | 0 | segmentLive and frozen_of_segments remain reachable. |
| 2752 → SignAdaptiveMoment2752 | 3 | 17,009 | 0 | 0 | Shared with Price. |
| Low → SourceLowLoad10_2752 | 11 | 13,320 | 11 | 13,320 | finalRow_loads_10_19 |
| Low → SourceLowLoad20_2752 | 9 | 10,757 | 9 | 10,757 | finalRow_loads_20_27 |
| Low → SourceLowLoad06_2752 | 7 | 9,137 | 7 | 9,137 | finalRow_loads_00_09 |
| Certificate modules themselves | 6 | 24,597 | — | — | Root and wiring |

**CONDITIONAL.** The two largest branches supply proofs the smaller
assembly took as inputs. Replacing them with hypotheses reopens those
gaps. Before crediting any row, rebuild the replacement and remeasure
the packed tree including its dependencies.
