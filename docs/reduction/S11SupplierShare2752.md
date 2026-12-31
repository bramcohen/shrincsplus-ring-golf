# S11 attribution after the signer redirects

Use the frozen four-root graph of SignerBoundary2752 and the 58
zero-cost bypass vertices of SignerBypass2752. Preserve their edges.
The source price charged when S11 follows BootComplete is different
from the price that would disappear on replacing S11.

Let R be the four roots, B the boot root and H the S11Complete
root. Write W for reachability and Z for the bypass set. Put

    F = W(H) ∖ (W(B) ∪ Z).

For vertex v write Wᵥ for reachability with v removed. Any file
in F ∩ Wᵥ(R) has a path independent of v. A replacement confined
to v cannot remove that path. Therefore at most F ∖ Wᵥ(R)
is removable within this attribution even by a zero-cost proof
at v. Conversely every vertex counted in this difference lies
below v because every path to it must pass through v. A real
replacement must charge its own dependencies and reprice any
affected signer windows, names and terminal deletions.

| Vertex | Reach within F | Exclusive modules | Exclusive B |
|---|---:|---:|---:|
| S11Complete | 3073659 | 166 | 1295301 |
| S11Installed | 2788983 | 88 | 353594 |
| RetainedIssue | 2023254 | 69 | 289548 |
| Top2752LostBound | 287574 | 6 | 230756 |
| Top2752ScanDown | 587838 | 26 | 308470 |
| A5Tail | 1909370 | 1 | 2034 |

These are separate counterfactuals. In particular 407 modules
costing 1778358 B survive even removal of H itself. The original
594 modules and 3151861 B before the 58-file adjustment remain
valid as an incremental price in the specified order.

Run `python3 -I -B docs/reduction/scripts/S11SupplierShare2752.py "$projection"`
on the frozen signer index and bypass list. Both input digests
are pinned in the script. Output SHA256
`4c356ff9d4633a1bebcf9a6464f6c17c346107c38f45da75f8d846ab7a522743`.
This is a calculation on existing price data, with no Lean check.

| Census ID | Stage | Owner | Evidence | Δ μG | Δ B | Δ s |
|---|---:|---|---|---:|---:|---:|
| 10.9.1 | 3 | astra-w17 | S11SupplierShare2752 | 0 | 0 | 0 |

No deletion proposed. Keep all of 7.2.2 including the key
and issuance proofs, the lost-root bound and the cap tail.
