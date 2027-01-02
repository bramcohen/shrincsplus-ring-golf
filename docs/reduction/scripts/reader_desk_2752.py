"""Check the pinned reader exports and build registration without running Lean."""
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
REV = "c06d8ed282ff87e9c6281c3f946e332b46ed3dd0"


def read(path):
    return subprocess.check_output(["git", "show", f"{REV}:{path}"], cwd=ROOT, text=True)


lake = read("lakefile.toml")
exports = {
    "ReachedGrants": ["seeded_shared_fresh_grants"],
    "DeepDeskWords": ["seeded_ring_options_of_other"],
    "RingFamily": ["ring_other_of_cells"],
    "RingAgreement": ["seeded_shared_ring_options", "seeded_shared_header_options",
                      "seeded_shared_common_desk"],
    "CommonSeven": ["installed_seven_grid"],
    "WeightedRowSeven": ["shared_seven_capacity", "shared_seven_competitor",
                         "shared_seven_population_iff"],
    "LiveTagProjection": ["installed_live_projection"],
    "LiveSevenBids": ["live_seven_joint", "live_seven_edges", "live_seven_full_price",
                      "exact_seven_bids", "exact_seven_paths", "exact_seven_result"],
    "InstalledSeven": ["installed_seven_reader", "installed_seven_from_rows"],
    "SevenSlack": ["seven_slack_iff", "seven_split_covers", "seven_split_candidate"],
    "WeightedExceptions": ["seven_exception_iff", "seven_population_allocation_iff"],
    "WeightedClauseTail": ["bound", "weighted_clause_tail"],
}
for stem, names in exports.items():
    module = f"Reader{stem}2752"
    source = read(f"src/{module}.lean")
    if lake.count(f'"{module}"') != 2:
        raise ValueError(module)
    for name in names:
        for prefix in ["theorem", "#print axioms"]:
            if not re.search(rf"^{prefix} {name}\b", source, re.MULTILINE):
                raise ValueError(f"{module} missing {prefix} {name}")
print("registered modules", len(exports), "selected declarations with axiom commands",
      sum(map(len, exports.values())))
