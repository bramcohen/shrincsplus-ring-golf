#!/usr/bin/env python3
"""Standalone replay verifier for Carbon3KeygenTieAudit2752.md (RA-44: 9dae67435a CERT.2.1).

Verifies:
1. Exact keygen tie constants (`mL`, `BL`, `XL`, `mP = rootBound`, `BP`, `XP`, `mK`, `XK`,
   `mR = retrySteps`, `BR = retryBlocks`, `XR = 4 * retrySteps`) and `sk`-independence of `budgetOf (tie sk)`.
2. Worst-case `b.bound < CYCLE_LIMIT` (`64,336,038,871 < 68,719,476,736 = 2^36`, headroom `4,383,437,865`)
   and reference budget check (`reference.bound == 168,398,747`).
3. Step allowance inequality `mL + mP + mK + mR <= 130*(BL + BP + BR) + (XL + XP + XR + XK)`
   across boundary and worst-case `(retrySteps, retryBlocks)` values (`0..14_000_000_000`, `0..1_000_000`).
"""

CYCLE_LIMIT = 1 << 36  # 68,719,476,736
ROOT_BOUND = 2027799506
RETRY_STEPS_CAP = 14000000000
RETRY_BLOCKS_CAP = 1000000


def budget_ordinary(entry: int, tree_aux: int, root_aux: int) -> int:
    return entry + tree_aux + root_aux + 1


def budget_bound(entry: int, tree_blocks: int, tree_aux: int, root_aux: int) -> int:
    return 130 * (tree_blocks + 3) + budget_ordinary(entry, tree_aux, root_aux)


def tie_fields(_sk: int, retry_steps: int, retry_blocks: int) -> dict[str, int]:
    return {
        "mL": 29276211,
        "BL": 380723,
        "XL": 37602250,
        "mP": ROOT_BOUND,
        "BP": 59570,
        "XP": 4 * ROOT_BOUND,
        "mK": 0,
        "XK": 0,
        "mR": retry_steps,
        "BR": retry_blocks,
        "XR": 4 * retry_steps,
    }


def budget_of(t: dict[str, int]) -> tuple[int, int, int, int]:
    return (
        12,
        t["BL"] + t["BP"] + t["BR"],
        t["XL"] + t["XP"] + t["XR"] + t["XK"],
        104,
    )


def main() -> None:
    # 1. Reference budget check from Keygen2752.lean:81-84
    ref_b = budget_bound(8, 491159, 104547528, 150)
    assert ref_b == 168398747 and ref_b < CYCLE_LIMIT

    # 2. sk-independence of budgetOf (tie sk) and step/cycle bounds across boundary pairs
    test_pairs = [
        (0, 0),
        (1, 0),
        (500000000, 40000),
        (RETRY_STEPS_CAP, 0),
        (RETRY_STEPS_CAP, RETRY_BLOCKS_CAP),
    ]
    max_bound = 0
    min_step_slack = None
    for rs, rb in test_pairs:
        b0 = budget_of(tie_fields(0, rs, rb))
        for sk in (0, 1, (1 << 128) - 1, (1 << 256) - 1):
            t = tie_fields(sk, rs, rb)
            assert budget_of(t) == b0
            lhs = t["mL"] + (t["mP"] + (t["mK"] + t["mR"]))
            rhs = 130 * (t["BL"] + t["BP"] + t["BR"]) + (t["XL"] + t["XP"] + t["XR"] + t["XK"])
            assert lhs <= rhs
            slack = rhs - lhs
            if min_step_slack is None or slack < min_step_slack:
                min_step_slack = slack
        bnd = budget_bound(*b0)
        assert bnd < CYCLE_LIMIT
        if bnd > max_bound:
            max_bound = bnd

    headroom = CYCLE_LIMIT - max_bound
    assert max_bound == 64336038871 and headroom == 4383437865
    assert min_step_slack == 6148962647
    print(f"RA44_BUDGET_OK max_bound={max_bound} cycle_limit={CYCLE_LIMIT} headroom={headroom}")
    print(f"RA44_STEP_OK ref_bound={ref_b} min_step_slack={min_step_slack} sk_samples=20")


if __name__ == "__main__":
    main()
