# The interior chain at 2,752: from `caseX` to `security_inputs` (28 Dec)

This note follows one inequality, the joint interior bound `totalCost exactRows ≤ 4271/2` μG, from
the per-case numerators `caseX` up to `images2752.Security`. It says which steps are proved in Lean
on main and names each input that is still open. The plan is
[InteriorFoldPlan](Uniform2754WorkerThreeInteriorFoldPlan.md). Module names are under `src/`.

**Status.** Every arithmetic step and every §2 premise is proved. The open inputs are the four
schedule premises `sched`, `pos`, `dom` and `hX` (§3–4 below). They wait on the route decision for
the schedule. The route under evaluation is the frozen band plan (§4 item 7), whose kernel time is
being priced against the gate.

## 1. The consumer

`SecurityInputsNarrow.security_inputs_fold` (`Uniform2752SecurityInputsFold`) states
`images2752.Security`. Its `hM1` group takes three premises, under the InteriorFold allocation:

    retain   ∑ i : Fin 26, retainedAt i ≤ F + 123/1000,   F ≤ 1432
    joint    totalCost exactRows ≤ J,                      J ≤ 2135.5
    late     lateSum ≤ L,                                   L ≤ 1144

The balance is F + J + L ≤ 4711.5, through `hM1_of_fold` (`Uniform2752LocalFourHM1Fold`). This
chain supplies `joint` with J = 4271/2 = 2135.5 exactly. That is the cap on main today. The
frozen band route of §4 item 7 needs J up to about 2,503.5 μG, so under it these caps move with
the re-booking. The other premises of
`security_inputs_fold` are outside this chain: the rank `Fact`, the reader `R`, the keygen floor
`hkg`, the `hH1` group (`Rp`, `hR`, `h16`, `h32`, `h64`, its own `A`, `B₁ … B₄`, marginals and cover,
`rest`, `hm`, `hf`), `retain` and `late`.

The `A` of the `hH1` group and the `A` of this chain are separate variables. `joint` is a closed
inequality, so the interior's `A` never reaches `security_inputs_fold`. The `Helpers` sets below
satisfy the `hH1` group's shape as well. Using them there is a choice for that line, not a
requirement of this one.

## 2. Arithmetic: proved

`joint_of_schedules` (`Uniform2752InteriorFoldJoint`) concludes `joint` at 4271/2 from the
physical premises alone. The arithmetic is discharged inside it:

* `joint_of_cases` (`Uniform2752InteriorFoldCases`) splits `D` into `D ∧ A` and `¬A`. The part on
  `A` is paid by the 21,114 cases (`cases k q`, `cases_card`), the part off `A` by the spill.
* `spill_ceil` (`Uniform2752InteriorFoldSpill`): the spill ceilings
  `⌈W(k,q) · spillS u q⌉`, 3,752,528 ticks in all.
* `caseT` (`Uniform2752InteriorFoldTicks`, generated): for every case,
  `W · caseX c / (u^q · 2^200) ≤ caseTicks c`.
* `case_total`: spill plus case ticks is 2,239,197,523 ≤ 2,239,234,048 ticks, 36,525 to spare.

No hypotheses remain in this part.

## 3. The §2 premises: proved

The event `A`, the helper sets `B₁ … B₄`, the four marginals `h₁ … h₄` and the `cover` of `¬A`
are built on the actual tickets in `InteriorFold.Helpers` (`Uniform2752InteriorFoldHelpers`):

| Set | Event for one helper | Hits that overflow | Marginal |
|---|---|---:|---:|
| `B₁` | centre at turn 0 | 34 | 1/u |
| `B₂` | centre at turn 4 | 19 | 1/(16u) |
| `B₃ b` | centre at turn 8 + 4b, b < 10 | 13 | 1/2048 |
| `B₄ b` | arrival in four-turn block b < 11 | 15 | 1/1024 |

`A` says that no count reaches its limit, so `cover` holds by definition. The marginals follow
from `site_eq`: the site at turn t is (2^t·o + R) mod 2049, where o is the owner and R is the first
t turn bits read backwards.

`joint_of_route` (`Uniform2752InteriorFoldRoute`) fixes these in `joint_of_schedules`. So `joint`
now rests on exactly four premises:

    sched : (k : Fin 3) → (n : ℕ) → Bool × ℕ × ℕ → Bucket n → Ticket → ℚ
    pos   : every case schedule is nonnegative
    dom   : on D ∧ Helpers.A, 1 ≤ ∑ over cases of sched
    hX    : for each case, avg avg sched ≤ caseX / (u^q · 2^200)

`joint_of_choice` takes `dom` in the form of `dom_of_choice` (`Uniform2752InteriorFoldDom`): one
case per draw, with schedule value at least one there.

## 4. The open inputs

### `sched`, `pos`, `dom`: route-dependent

The form of `sched` fixes the target of `hX`, so these wait on the route decision. What is
route-independent is proved:

* **Case choice.** `deepDate` (`Uniform2752InteriorFoldDom`) gives the unique failure date of a
  draw in `D`, and `plain_mem` gives its plain case (the other branch at the last limit). So `mem`
  in `joint_of_choice` holds for the plain choice. `limit_mem`, `last_mem`, `mem_other` and
  `mem_triple` handle membership in `cases`.
* **Positivity** is immediate for any schedule built from the recurrence weights (§4 of the plan):
  products and sums of nonnegative rationals.

**Open:** the schedule itself, and its `one` (value at least one on the chosen case).

### `hX`: the schedule bound

`hX` is the physical comparison of plan §§3–5, case by case. These parts are proved:

* **Product law** (`Uniform2752InteriorFoldLaw`, `Uniform2752InteriorFoldCaps`). The target and each
  helper are transported along `draw`: `avg_draw`, `avg_bucket_draw`, `avg_prod`, `avg_fst`,
  `avg_snd`. The sites through turn 44 read only the `Core` (`site_draw`), the terminal reads the
  `Core` and column (`terminal_draw`), the turns before 44 are `Core` bits (`dir_draw`), and the rank
  digits are the `Vector11` coordinate (`digits_draw`).
* **Coverage, C1–C3** (`Uniform2752InteriorFoldCover`). These are the unresolved bit at the first
  date (`unres_of_not_direct`, `unres_at_first`), the slots before j (`pre_slot`, `pre_slots`), and
  `claim1`: with D and O empty, the outer child is joined and unvisited at t + 2.
* **Coverage, C4** (`Uniform2752InteriorFoldCoverage`, `Uniform2752InteriorFoldCaps`,
  `Uniform2752InteriorFoldBookCaps`, `Uniform2752InteriorFoldBooks`). This is the coverage that
  caseX uses, `c_t ≥ 256 − W_K(t+10, 256)`, at the three-word caps
  K_s = min(reach(z,s), U_s, D′_(s+1)), K_46 = q (`coverageBook`). The caps are proved for every
  load 4 ≤ q ≤ 28 with no premise (`Books.caps`). Each load's `valid q cap28` and
  `Cyclic.Book q cap28 U D′` is a `decide +kernel` check in a generated module
  `Uniform2752InteriorFoldBook<q>` (`generators/InteriorFoldBooks.py`). These checks take 4.8 to
  6.6 s of user time per load and 140 KB of source for all 25 loads. The script's `−2·[t=35]`
  only weakens its figure.
* **First Lemma 1a, C6** (`Uniform2752InteriorFoldNear`). The A, D and O coordinates of the near
  sites (`near_A`, `near_D`, `near_O`) are mutually exclusive (`near_exclusive`). Only the near
  boundary x = 2^i can be shared (`first_A`, `first_D`, `first_O`).
* **Recurrence soundness** (`Uniform2752InteriorFoldRecur`). The block recurrence equals the path
  sums (`V_eq_path`, `E_eq_mark`). Integer upper vectors bound it (`upper`), and so does the entry
  sum (`entry_bound`). Limits admit a path once (`admit_unique`). There are also the grouped-count
  change of variables (`grouped_check`) and upper quotients (`quot_check`).

Open, in plan order:

1. **The X boundary for f ≤ z − 1.** The X markers come from the outer-child frame of slot j + f.
   This is the next route-independent item, not yet assigned.
2. **The positive cover F_t** on top of the coverage c_t (First §5). Its form depends on the route.
3. **First-marker sieve** (Interior §3). It needs the depth-nine gap bound through date 43, and an
   enumeration that covers each minimal set.
4. **Label matching** (Interior §4). It needs a backwards bound for each feasible prefix of the
   assignment order.
5. **Guard** (Sites §5). This is the separation at dates 44 and 45, plus the equivalence of mask
   union 15 with `Guard`.
6. **Root elimination** (Interior §5). The ordinary inequalities must hold for every permitted
   subset of outgoing heads.
7. **The per-case check `hX` at `caseX`.** This means recomputing each case's entry vector against
   its numerator. A direct kernel replay of all 21,114 cases was measured at about 130 h, far over
   the time gate. The route now under evaluation is the frozen band plan
   ([InteriorFrozen](Uniform2752InteriorFrozen.md), branch `bramcohen/w2-interior-frozen`): 9,284
   scalar bands over 3,825 groups, each band the unmodified Fold at its upper endpoint, with no
   change of measure. It prices at J = 2,503.27 μG against about 2,503.5 available, so it needs the
   revised allocation (§1). Its kernel time is being priced: about 25–70 thread-h for the band
   design against a 20 thread-h gate, and a packed slab design is being costed. Under that route
   the cases, `caseX` and the tick tables of §2 are replaced by the bands. `joint_of_route`'s
   §2 premises (`Helpers`) and the proved parts of `hX` above carry over unchanged.

## 5. Summary

| Step | Lean | Status |
|---|---|---|
| `joint` premise of `security_inputs_fold` | `joint_of_route` | reduced to `sched`, `pos`, `dom`, `hX` |
| arithmetic (spill, ticks, total) | `joint_of_cases`, `spill_ceil`, `caseT`, `case_total` | proved |
| §2 helper sets, marginals, cover | `InteriorFold.Helpers` | proved |
| case choice for `dom` | `dom_of_choice`, `deepDate`, `plain_mem` | proved; schedule open |
| product law | `Law`, `Caps` (`dir_draw`, `digits_draw`) | proved |
| coverage C1–C4 at caps K | `Cover`, `Coverage`, `Caps`, `BookCaps`, `Books` | proved |
| First Lemma 1a | `Near` | proved |
| recurrence soundness | `Recur` | proved |
| X boundary, F_t, sieve, matching, guard, roots | — | open |
| per-case `hX` | — | route under evaluation (frozen bands; kernel time) |
