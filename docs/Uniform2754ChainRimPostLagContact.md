# Primary departures, split endpoints and secondary appointments

This extends [the residual decision table](Uniform2754ChainRimPostLagDecision.md).
All costs are in μG. These are diagnostics conditional on the release model, not certified prices. Each residual total replaces **273.058957** on the original q16_early grid. A lower result improves the forecast. The mixed reference retained here is 139.502138. The ordinary component is separate. Tables must not be added to each other.

## Positive prefix

Use [the positive-prefix argument](Uniform2754ChainPrefixReview.md). At a specified point M charged with r available labels, the assigned tier and at most e unassigned departures at M−11 give cost at most (r+4+e)/2048. For a positive schedule, prefer an actual departure whenever there is one. This is the same priority convention used by PreferredLedger. If there are h departures at a date, at most max(0,h−1) are in excess. At a word with k entering centers, a visitors, x synthetic starts and z outgoing centers, the entire departing population costs at most k+a+x−z in the positive word model. Charging the entire word instead of the actual date also counts visitors that need not be departing centers at all.

A departing label can only be selected once. In the expansion into regular and excess terms, summing one excess label over its possible appointment indices i therefore costs a multiplier at most 1+Σᵢ 1/(q−i+4). Here i starts at zero and counts labels removed previously. In the reverse case use the earlier disclosure in place of the final marker. It still removes that one label. There are n appointments, priced at the end of the recurrence. Take H = Σᵢ₌₀ⁿ⁻¹ 1/(q−i+4) using the next cap in 4,5,6,7,8,10,12,16,20,24,28, truncated to q. Prefix departure dates for these disclosures lie in j−10 through j−1. The whole positive prefix, including the earlier pair accounting, remains inside the word price.

* [Prefer](Uniform2754ChainRimPostLagPrefer.csv) charges (1+H)^e in every earlier word touching those dates. This costs 168.848086 before mixed vs 135.982533 in [Adjusted](Uniform2754ChainRimPostLagAdjusted.csv), an increase of 32.865553. These two comparisons keep the older synthetic treatment.
* For a fixed list of appointments, partition H into h_w by exposed word, with any unused amount assigned to a dummy word with zero excess. The multiplier is at most exp(Σ h_w e_w), bounded by Σ (h_w/H) exp(H e_w) by convexity. The h_w are fixed by the appointment list and do not depend on the prefix paths. Thus we can sum each enhanced prefix over all histories before taking the largest of the resulting word prices. We use the rational upper (1−H/256)^(−256 e_w) in place of exp(H e_w). When there is only one exposed word keep (1+H)^e. No exponential evaluations are needed in the eventual exact proof.

## Synthetic right branch

Let Y be the first ten target bits in the normalized frame after j, and let U be its first c bits. The age-c target is X = 2^c + U and the selected rightmost site is 1024 + 2^c. An immediate use is possible only at U=0. Let δ be the next target bit and b the next selected-label bit in this frame. At U=0, b=1 lands at 2X and b=0 at 2X−1. Use these four distinct word prices.

| δ | b | Charge |
|---:|---:|---|
| 0 | 0 | Inert, no extra word visitor |
| 0 | 1 | Joins the center |
| 1 | 0 | Silent rank comparison |
| 1 | 1 | Direct sibling |

At a rank mask m and slot i the last two prices use F[m AND 2^i] and the indicator that i is absent from m, respectively. Subtract both from the ordinary visitor polynomial for the center term, retaining its outgoing component. [Synthetic.py](Uniform2754ChainRimPostLagSynthetic.py) checks that averaging the four gives the old polynomial when all are given the same counter. The actual split does not count the inert role as a visitor. Averaging over b uses a fresh direction after the prescribed primary appointment. The δ cases are kept distinct through the full target-prefix calculation.

The b=0 cases use only the lower half of the original projected interval and lose one free direction. Extend the word premium through age 11+c and the terminal envelope back to j=23, with the doubled density before saturation. The b=1 cases have entered the ordinary visitor accounting. For U>0 no visitor bonus is needed. The coincident pair when U=1 and c>0 can serve a missed test at c−1 only. That belongs to the mixed component. It cannot coincide with the reverse waiver, since the first zero in the target prefix is strictly after position 0 for c=1, and is 0 for c>1.

[Right](Uniform2754ChainRimPostLagRight.csv) applies this split to Prefer. [Jensen](Uniform2754ChainRimPostLagJensen.csv) also uses the one-word convexity bound. These cost 156.575595 and 151.843641 before mixed. These historical trials, like Adjusted and Prefer, use the maximum over eligible slots in each word. **That maximum alone does not justify the tagged derivative.** A single label can have several eligible slots. Use the sum of eligible premiums with the tagged derivative, or an untagged derivative with the maximum. In these split tables the diagnostic endpoint_only column gives the inert branch alone and should not be compared to the corresponding control from a nonsplit run.

## Secondary support

[Contact.py](Uniform2754ChainRimPostLagContact.py) checks the following support classification over all prefixes. Write f=1…9 for the age of the later miss relative to j, k for its appointment depth, d=f+k for the absolute appointment age relative to j+1, and b for its position in 0…2^k. Let X be 2^f plus the first f bits of Y. In the primary frame the later point is

* (X−1)·2^k + 1024 + b if X is odd
* (X+1)·2^k + (2^k−1) − 1024 − b if X is even.

All positions are modulo 2049. Intersect with the forward image of the earlier site, in chronological order. Relative to a selected primary token (c,x), the only possibilities through age nine are

* d<c requires c=9, f the first zero position numbered from one, b=0 and x<2^(8−d). The charge of a full waiver at f followed by its prescribed 9−d remaining directions covers this case. The k=0 case is already in the reverse pair price and must not be added again.
* d=c requires x=2^c, U=1, b=0. This is a donation at the right endpoint.
* c<d≤8 is impossible. At c<d=9, only x=0 is possible.

For d≥10, use the actual projected intersection modulo 2049. For each compatible primary token before the later appointment, the relevant pre-span is d−c, shortened by one when a first bit was disclosed. The lag, terminal truncation, previous direct releases, length remaining after the partial donation, and joint contributions from several selected labels still need to be included in a justified price. The optional LAG_CONTACT and LAG_MIDDLE sweeps are sensitivity tests only.

## Replay

Start in trade2755 with the environment and source data from the decision guide. Each change of options requires an empty output folder. Leave optional contact and middle flags unset for the no-middle replay. C++ now also needs the adjacent Contact.hpp file.

```bash
P=Uniform2754ChainRimPostLag
c++ -std=c++17 -O3 "${P}Spectrum.cpp" -o /tmp/LagProject
export LAG_LEDGER_CAP=2 LAG_END=2 LAG_TAG=1 LAG_WAIVE=1 LAG_PRECISE=1 LAG_COMPENSATE=1
export LAG_WORKERS=2 LAG_BETAS=0,.75,.875,1
unset LAG_PREFER LAG_RIGHT LAG_JENSEN LAG_SUM LAG_CONTACT LAG_MIDDLE
for name in Adjusted Prefer Right Jensen Sum; do
  case "$name" in
    Prefer) export LAG_PREFER=1 ;;
    Right) export LAG_RIGHT=1 ;;
    Jensen) export LAG_JENSEN=1 ;;
    Sum) export LAG_SUM=1 ;;
  esac
  root=/tmp/LagProject"$name"
  python3 -B "${P}Derivative.py" "$root" {4..28}
  python3 -B "${P}Spectrum.py" "$root" /tmp/LagProject {4..28}
  python3 -B "${P}SpectrumReport.py" "$root" "${P}$name.csv" 0 .75 .875 1
done
```
