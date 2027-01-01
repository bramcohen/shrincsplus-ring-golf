# Required displacement in the two-core serial plans

W21.73 tests compatibility of proposed cuts. Count zero new
bytes, μG and seconds on top of the component rows. Use the
conditional one-process model of WholeSpeed2752 at 7d5042a9a
with a 9.40 s serial startup and the WholeAsync2752 witnesses.
No assumptions about actual gate compliance follow from the
historical failures or from this calculation.

## Time equation

Let B = 60640.995204 body CPU seconds in flat C56. Suppose
D body seconds require one core with no other process running.
For n launches require the work and idle budget

    B + D + 18.80 n + 2e ≤ 72000 + x + 2y.

Here x is the saving outside D, y is the body saving on the
one-core jobs themselves and e is extra serial body work.
The remaining bodies could at best use both CPUs. Thus saving
a second inside D reduces both work and forced idle by one.
Never book the idle reduction as additional CPU savings.
This test assumes those jobs stay serial and their membership
in the schedule is unchanged. Any replay, changed dependencies,
memory effects or additional launches must be priced separately.

After PC and PQ use x = 850 from W21.62–64, y = 830 from
W21.65–66 and W21.71 on the six FullLowShape donors. Charge
e = 20 for W21.55 as if entirely serial, assuming a serial
implementation. This package adds 28000 + 55000 − 420000 =
−337000 B relative to the PC, PQ and S5 baseline. It changes
body CPU by −1660 s and work plus forced idle by −2470 s.
The arithmetic assumes the modeled gains occur together.
In particular W21.71 applies to the remaining grouped work.
Exclude W21.67–69 because they require the later selectorBill
baseline. Keep the original scalar placeholders.

## Necessary conditions

For the nine successful serial donors let D = 6774.91. With
the failed E charge kept serial as a placeholder let D = 8100.13.
The last two lines instead put all 45 mandatory singletons of
the narrow layouts at one core with D = 9191.855. In those
lines assume the x saving falls outside that set. If any of x
is on those singletons, add that part once more on the right
and recompute. Margins are in worker seconds. The last column
is the minimum common fraction of net x,y savings for this
test, rounded up in units of 0.001, with e unchanged.

| D | n | Margin at full x,y | Required y at full x | Fraction |
|---:|---:|---:|---:|---:|
| 6774.91 | 283 | 1733.694796 | 0 | 0.310 |
| 6774.91 | 371 | 79.294796 | 790.352602 | 0.969 |
| 6774.91 | 499 | −2327.105204 | 1993.552602 | 1.928 |
| 8100.13 | 189 | 2175.674796 | 0 | 0.134 |
| 8100.13 | 283 | 408.474796 | 625.762602 | 0.838 |
| 8100.13 | 371 | −1245.925204 | 1452.962602 | 1.497 |
| 9191.855 | 189 | 1083.949796 | 288.025102 | 0.569 |
| 9191.855 | 283 | −683.250204 | 1171.625102 | 1.273 |

The 283-launch E scenario leaves at most 204.237398 wall
seconds for additional serial work. Even this conclusion
assumes the rest achieves two effective cores. With only the
nine serial witnesses and 371 launches a 40-second serial
overrun already exceeds the margin. For TR14 at 68895.733065
body seconds and ideal two-core use of **all** bodies, the
1660 s CPU reduction permits at most 253 launches. Thus the
283 plan still fails in that model before adding forced idle.

For a direct pilot rejection test, in microseconds use

~~~lean
theorem serial283_required (x y wall : ℕ)
    (bound : 60640995204 + 8100130000 + 18800000*283 + 40000000 ≤
      2*wall + x + 2*y)
    (other : x ≤ 850000000) (deadline : wall ≤ 36000000000) :
    625762602 ≤ y
~~~

Substitute the deadline and other bound. Subtracting the
constants gives 1251525204 ≤ 2y. Cancel two. This tests the
combined six-shape saving at the stated limit on other cuts.
If only part of the package is implemented, use the actual
time equation with its own overhead.

Run python3 -I -B docs/reduction/scripts/ReaderPilotWindow2752.py.
Output digest with LF
258dc4ef08e03013d9c8e6ca1ac1f5f116b18f39e12557845da0efabdab7814d.
The script also prints formal negative launch caps when the
corresponding serial allocation fails even at zero launches.
