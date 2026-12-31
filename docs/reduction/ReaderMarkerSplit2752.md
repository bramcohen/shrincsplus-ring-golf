# Optional marker suppliers for the Reader population bound

For W21.129 apply ReaderDirectResidual2752 at 0ecc91837 on e865aa370.
The retained residual_pop quantifies over Kc and uses it only via
the population sum and the per-row comparison. The direct specialization
therefore takes ReaderAllowance.count and the two Inputs projections
as supplied. It needs no identification of that count with kcOf.
Keep residual_pop generic and avoid a reverse import into Nonce.

On this base the marker declarations occur only in ReaderResidual2752
and ReaderPopSuppliers2752. Move kcOf through hKb_of_markers together
with hI_of_vp_fibers, then hI_pop_of_dest_fibers, in their original
section contexts to ReaderMarkerAlternative2752. Preserve the local
thresholds and queries. Keep middle counts, time and cardinality
bounds, placed exchange and pre-exchange tape payment linked.
Compare the retained two-file sum against 37806 B on the direct
route only.
