# Recommended fixed physical padding pilot

If RS-10b lands, use [LateAfterRegen2752](LateAfterRegen2752.md) instead.

Use this as the entry point for the paper route on the post-RS-08
inventory at 696ed294df502255cfa79f193d2b179be496ce18. This selection
supersedes the separate frame-only optimizations. It keeps the outer
receipt split unchanged.

| Family | Retain these loads for each applicable width | Ticks |
|---|---|---:|
| First + Middle | 29,30,31,32,34,36,38,40,42,45 | 488847697 |
| Sweep | 47,51,56,62,68,72,73 within the live range | 20700058 |
| Final | all original loads | 114961936 |
| Late direct + projection | 9,12,14,15,17,19,20,22,24,26,28 | 1116111190 |
| Late incomplete | unchanged | 384789314 |

Run `python3 -I -B docs/reduction/scripts/FixedPhysicalPad2752.py`
with the inventory commit locally available. This recomputes the
fixed prices from existing rows independently of the optimization
scripts, checks the projected payment index set, and sums the exact
Git blob sizes of the named files. It does not run Lean.

## Proof order

1. Prove helper inclusion for regular and blocked. Prove the
   indicator extension in [HeavyExtension2752](HeavyExtension2752.md).
   For late dates take 7 - k.val initial turns as described in
   [LateWholePad2752](LateWholePad2752.md).
2. At retained endpoints recover unrestricted physical bounds. Use
   [HeavyExtensionPrice2752](HeavyExtensionPrice2752.md) on the first
   and middle dates, and [JointPhysicalPad2752](JointPhysicalPad2752.md)
   on Sweep. Apply large_rows at keepAll with the actual rational
   sums before taking the joint first and middle ceiling. The high
   inequality is 109 * 4002/4379 + 624509691 / 2^20 ≤ 71358/100.
3. At each late endpoint combine the pointwise direct certificate
   of [LateEndpointOnly2752](LateEndpointOnly2752.md) with the
   projection payments. Extend whole, then add pooled incomplete
   once. Do not extend a chosen class or a failed completeness test.
4. Apply hM1_of_balance with F=1136 and J=4271/2. This requires the
   tight joint result before weakening. The low inequality is
   1136 + 4271/2 + 1500900504 / 2^20 ≤ 9423/2. Retain the 0.123
   adjustment in its original place. The wider column exchange is
   unnecessary here.

## Scope of the estimate

Seven S1b load pairs and eleven late groups of five files total
69 files and 1945423 raw bytes at the same inventory commit. This
includes neither Sweep nor any speculative secondary saving. It
overlaps the existing H-pad and RP-2 lines. It cannot be added to
those estimates. It is a gross candidate deletion before adapter
costs and actual reachability. The proposed proof has 30 S1b
width/load endpoints, 18 Sweep endpoints, 33 late endpoints and
the original Final and incomplete checks. Earlier all-load dispatch
theorems must be bypassed. The actual size and kernel costs, and
the Lean proofs of extension and restricted dispatch, remain open.
