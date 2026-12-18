# Terminal cutoff sensitivity

The stored estimate is 114.232325700 μG over loads 3 through 28. A positive change costs that many μG of total room. This is a diagnostic only. The [runner](Uniform2754ChainDueAudit.py) regenerates the C++ calculation, sets both DUE_ALL and DUE_CLOSED to 1 and prints both differences. Without DUE_CLOSED, load 5 gives 0.000000145 instead of 0.000023088. That setting would miss previously completed cases.

| Load | State threshold | Six activations | Eight minus six, μG |
|---:|---:|---:|---:|
| 5 | 0 | 0.000023088054 | 0 |
| 8 | 0 | 0.009329864497 | +0.000000000024 |
| 10 | 0 | 0.108574084594 | +0.000000004735 |
| 15 | 1e-20 | 3.381389061006 | +0.000003498026 |

All four six-activation results match the saved decimals at full printed precision. Load 5 was also rebuilt from freshly generated input files. These numbers cannot bound the unsampled loads. Increasing the cap affects multiple stages at once. There is no independent estimate of the discarded states at load 15 in this table.

Run from this directory with a C++20 compiler and the original numerical input dependencies.

    python3 -B Uniform2754ChainDueAudit.py 5 8 10
    python3 -B Uniform2754ChainDueAudit.py 15 23 --threshold 1e-20

The remaining argument must cover every omitted path once, including early and terminal activations, reconcile the terminal prices with the actual retained-state rule and bound numerical error. Do not extend the 0.123 μG allowance for 26 or more arrivals to lower counts without a new bound.

## Separate issue with terminal prices

The saved run uses the ordinary menu. In [indexedCell](../src/Uniform2754SmallDueExact.lean) the radius is four and the withheld count depends on muted choices. Each muted choice withholds another 2^(d+1) at the first date and reduces the corresponding later demand by the same amount. A larger activation cap alone cannot address this.

The diagnostic [tariff runner](Uniform2754ChainDueTariff.py) splits by the number r of forced sites. Here r is the number of set bits in twice the earlier mask plus the entering bit. The baseline has DUE_ALL=1, DUE_CLOSED=1. F_MAX=0 prices the zero branch and F_MIN=1 the rest. Test the latter using radius four and MU_MIN=1 MU_MAX=8. On each slot and count k take the coefficientwise maximum over 1 to min(k,8). This is a stress test. It may combine incompatible choices across coefficients. It does not assume the menu gets cheaper monotonically. The zero branch still needs a justification for the ordinary radius or a radius-four replay. The overflow calculation must use compatible prices.

At load 8 and cap 8 the two old parts are 0.009180229134 and 0.000149635387 μG. Their sum agrees with the unsplit replay within 1e-15 μG. The modified second part is 0.000175740349 μG. These small cases do not price the heavy loads. No savings are claimed.

    python3 -B Uniform2754ChainDueTariff.py --cpp /tmp/terminal.cpp --input /tmp/radius4
    python3 -B Uniform2754SmallDueInput.py /tmp/ordinary
    c++ -O3 -std=c++20 /tmp/terminal.cpp -o /tmp/terminal
    DUE_ALL=1 F_MAX=0 /tmp/terminal 8 8 1e-20 1 /tmp/ordinary
    DUE_ALL=1 F_MIN=1 /tmp/terminal 8 8 1e-20 1 /tmp/ordinary
    DUE_ALL=1 F_MIN=1 MU_MIN=1 MU_MAX=8 /tmp/terminal 8 8 1e-20 1 /tmp/radius4

[Collect](Uniform2754ChainDueCollect.py) expects only unsplit original-menu cap 9 logs for loads 3 through 14 and cap 8 for 15 through 28, threshold 1e-20. It rejects incomplete data unless explicitly run with --partial.

## Current grouped replay

The current calculation replaces the single stress maximum with [groups](Uniform2754ChainDueGroups.py) at cap eight and threshold 1e-20. Each retained terminal term has one entering bit and a unique earlier part of its ordered mask. Their combined bit count r ranges from zero to four. The injection of the two owners at each forced site gives 2r ≤ k. For r positive the number of muted labels is between r and 2r inclusive. Generate the complete first menu separately for each feasible muted count before taking its coefficientwise maximum. Keep the ordinary menu for r zero. For the others update the radius and the two withheld amounts. The different groups are summed, never maximized against one another. This replaces the earlier stress run for estimating retained terms.

The [reporter](Uniform2754ChainDueGroupReport.py) needs a complete macOS time log and all groups for each load. A partial total compares only the corresponding saved rows. It excludes cutoff, numerical error and physical comparison charges. Rebuild from the directory containing these files in a clean shell, with an empty results directory.

    python3 -B Uniform2754SmallDueInput.py /tmp/ordinary
    python3 -B Uniform2754ChainCompactWindowLedgerDueTail.py > /tmp/radius4fees
    python3 -B Uniform2754ChainDueGroups.py /tmp/terminalgroups.cpp
    c++ -O3 -std=c++20 /tmp/terminalgroups.cpp -o /tmp/terminalgroups
    mkdir /tmp/terminalresults
    for q in {3..28}; do
      /usr/bin/time -l /tmp/terminalgroups "$q" 8 1e-20 1 /tmp/ordinary /tmp/radius4fees >"/tmp/terminalresults/$q.out" 2>"/tmp/terminalresults/$q.time" || exit 1
    done
    python3 -B Uniform2754ChainDueGroupReport.py /tmp/terminalresults
