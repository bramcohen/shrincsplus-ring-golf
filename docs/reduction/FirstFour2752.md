# Four further dates in the Interior comparison

Use [FirstSmall](FirstSmall2752.md) to discard load 3. For 4 ≤ q ≤ 28,
u = 16·2^k and J = {28,29,30,31}, define X(u,q) by summing
Interior.bracket over j in J, both branches and all successive exit
intervals, starting the first interval at zero with no subtraction.
Make just the two price changes below. The proposed row inequality is

    W k q · (∑ j ∈ J, prob q (fun a r =>
      deepAt j k q a r ∧ MiddleBand.allowed (physical k q) a r))
      ≤ ⌈W k q · X(u,q) / (u^q · 2^200)⌉.

Here W is LargePort.W. This is a paper reduction to the comparisons
in [Interior](Uniform2754WorkerThreeInterior.md) and
[Large](Uniform2754WorkerThreeLarge.md). Both still require formal
verification.

## Changes and boundary cases

1. Use the second cap vector in [FirstWindow](FirstWindow2752.md)
   at every invocation of mandatory and in the fallback height-two
   test. This suffices for the same lower bound on occupied cells
   in Interior §3. The two sites of a triple after j are supported
   throughout J. The earliest allowed marker age is zero.
2. At 44 add three to the nontriple site numerator in units over
   2048 before rounding. Indeed n = 44−j ranges from 13 to 16.
   The near exit at j+z+2 has lag nine exactly when z = n−11,
   hence only for z between two and five. Triples have z ≤ 1.
   The lag-ten allowance is already included. Every direct head
   has n ≥ 11, where the ordinary allowance covers all residues
   by Large §3. These three units are independent of the exit
   bracket and the incoming flags.

The first block has a = 28. Its last marker date is at most 40,
so the two first-label deductions through a+10 and through a+12
apply without crossing the guard. For any slot after j the bound
on its latest request is still min(t+9,45). A request moved to the
end of its own block can cross other prescriptions only through
43. The crossing argument of Interior §4 therefore still applies.

A free slot or compulsory arrival can now be in block nine.
In fact j+d ≤ 37, so only slots 36 and 37 are new beyond the
outgoing range. The free case deletes its fee in each mask product.
It cannot change the outgoing flag, which is identically zero
there. The arrival case uses the law with its forced day, with
one extra arrival in the exit count and none in the ordinary
arrival power. The unrestricted last-block limit in Interior.cap
applies also to this modified block. Its ordinary continuation
still uses the entering flags. A separate immediate release is
already covered by step 2 and the ordinary lag-ten units.

Thus the same backwards recurrence works. At b = 7 combine the
unchanged continuation and the possible single modifications.
On each exit interval use its upper prices in both evaluations,
rounding the first product up and the subtracted product down.
Summing gives the displayed inequality by Interior §§5–6.

## Numerical test

Run python3 -I -B docs/reduction/scripts/FirstFour2752.py from
the root. Optional arguments select distinct loads. The script
uses historical input at 1a72f82bd73ed78793bd58ca454b82a85abbea00
and alters only a temporary copy of the Interior price code.
The three pool prefixes through 28 agree with the present base-89
encoding. The digest covers lines of load, width and ceiling
in increasing order, separated by spaces with a final newline.

A pilot at loads 18 and 28 gave respectively 6,847,563 and
831,045 ticks, with combined row digest
5d3bfb82eb3864e918ae8e6235e9b2bb10cd096398125c580943149686c54b6f.
These are sample outputs. The full sum is pending.

Add the resulting ceilings to the 2,132,570,680 ticks of Interior,
which already includes the spill for each pair. The added sum must
fit 1,589,321,473 ticks for zero debit. To use that earlier price,
apply the Interior calculation to its scheduled portion before it
adds the spill. Apply FirstWindow to the union once. Adding two
bounds on unrestricted draws with an omitted spill on one set
would not justify this arithmetic.
