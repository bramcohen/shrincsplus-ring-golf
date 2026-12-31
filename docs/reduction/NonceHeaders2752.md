# Where the header bytes go

The 8244250 B category in SourceStructure2752 at f5ee41038 is
statement text, including definition headers. A separate 4708093 B
pays for setup, scopes, comments and bundle edges. Together these
are 12952343 B of 43731904 B after the original S1–11 adjustments.

New incremental flags HP and HC together target **48013 B**.
ND at fcd5ddcb4 is another 47576 B before subsequent overlaps.
Spend 0 μG and credit 0 CPU s for each of these three. Only
bundling reduces predicted launch time here.

## Reproduction

Run `python3 -I -B docs/reduction/scripts/NonceHeaders2752.py PROJECTION`
with the frozen S projection and window780.tsv beside PROJECTION.
This extends the original source classifier and checks both totals.
It uses frozen graph byte counts and text only. No compiler or
dependency resolution. Families use the original nearest-size
source screen. Unclassified modules remain unclassified. Within
each module allocate the post-cut statement and setup subtotals
in proportion to the original categories by cumulative integer
division, in sorted key order. Numbers are sensitivities.

| Statement component | B |
|---|---:|
| Theorem, lemma, example and instance signatures | 5410137 |
| Definition signatures | 1143652 |
| Declaration names including written qualifications | 653318 |
| Declaration keywords, modifiers and leading attributes | 522555 |
| Structure fields and signatures | 404039 |
| Abbreviation signatures | 58667 |
| List definition prefix, unsplit | 34614 |
| Inductive declarations | 17170 |
| Class declarations | 98 |

The classifier enters a declaration on a recognized initial keyword,
stops charging signatures at the first assignment and prices
large numerals separately. Thus a local assignment can truncate a
signature and a declaration without assignment may include subsequent
lines. Many one-line arithmetic checks are classified as cases.
The name total is an opportunity screen, not bytes removable.

| Other setup component | B |
|---|---:|
| Opens | 1268477 |
| Options | 960012 |
| Axiom print lines | 599585 |
| Variable lines | 366772 |
| Other setup | 146722 |
| Noncomputable section | 96124 |
| Blank lines | 60979 |
| Line comments | 39887 |
| Residual import lines after local edge accounting | 12127 |
| Other comment starts | 1910 |
| Other hash commands | 964 |
| Section lines | 835 |
| Attributes | 162 |
| Namespace and named end lines | 605736 |
| Standalone block comments including docstrings | 396378 |
| Anonymous wrappers, 8695 × 13 | 113035 |
| Bundled local imports, 3199 × 12 | 38388 |

Before the window replacement the local import estimate was 689677 B.
Keep audit commands for every retained theorem. Do not remove the
remaining documentation without checking licenses and directives.
The largest raw option runs are 2439 each of maxHeartbeats 0 and
maxRecDepth 1000000 in Product. The 2036 within-file repeats of each
are already inside planned Product replacements. Never count those
on top of PB. The residual screen has just 463 B of repeated inline
options. Retain option values and boundaries for these.

## HP, disable profiling on submission copies

At 315d20a4c see ShrinkTrimB500At0Slice2752 before r0h0.
Across 74 ShrinkTrimB slice files, 70 contain 1250 full lines
`set_option profiler true in` including 28 B each with LF.
Drop exactly these prefix lines. Each applies to its following
command only. Keep the theorem and kernel decision untouched
when retaining a piece. For the combined row replacement leave
the new row unprofiled. RimTrimRow2752 at c33a216dd counts only
theorem, proof and report lines, explicitly excluding this saving.
ReaderOpen at the GateVerdict exclusions omits ShrinkTrim.
**35000 B**, low integration risk. If per-command profiles are
required in a development job, keep them there. Require unchanged
declaration types, terms and reports in the submission check.

## HC, share the noncomputable region

In the frozen window order admit only files with a single literal
noncomputable section after an initial sequence of namespaces,
opens and ordinary options, followed at the end by an anonymous
end and the reversed namespace closings. Reject inline options
in that prefix and unmatched comment markers. Within a bundle
use contiguous runs only. Retain separate module scopes as in
the window plan. Enclose each run once in a noncomputable
section and remove the corresponding original pairs. Moving the
flag across pure scope commands is valid when no declarations
or other effects intervene and the original scope stack and
visibility at each declaration are preserved. Check actual syntax
before emission. Reject files with nonlocal effects or unmatched
inner scopes. Keep ordinary option and open command edits from
ReaderOpen separate and recompute on the final schedule.

For n admitted modules in r runs this saves (n−r)·26 B.
The full screen gives 3770 in 488 runs, 85332 B gross.
The conservative residual family screen gives 1276 in 275 runs,
26026 B gross. Hold half back for failed placements and later
edits. **13013 B**, medium risk. No namespace lines, open lines,
option lines or anonymous window wrappers are counted. Reprice
if a replacement removes entire modules or changes the runs.

## Repeated statements and imports

Erase the declared theorem name, normalize whitespace, and count
one instance per distinct file for each complete statement through
the assignment. The second and subsequent instances total 303095 B
in 1087 shapes. Also replacing decimal runs by zero gives 651803 B
in 713 shapes. These alternatives measure raw text before discounts.
The residual analogues are 34312 B in 186 shapes and 50907 B
in 244 shapes. Neither is a proof of equivalence. In Alt130 and
Alt131 at cae8a714ff the charges statements match textually, yet
A is 130 in one and 131 in the other. Their denominators differ.
Share a parametric lemma only after identifying all local constants,
section parameters and independent numerical premises. The largest
full-screen cases are Product and Rim already subject to replacements.
Credit zero here beyond ND, ReaderHeaders and the selected family cuts.

A common prelude can share actual definitions. It does not convey
the caller's local scope choices. Importing a union of dependencies
can enlarge the environment and create unwanted edges. Use the
existing window plan and the equal-prefix ReaderOpen cut within it.
The 62546 B net ReaderOpen estimate at 20a84eb08 belongs to that
plan only. On the independent full timing inventory LaunchBundles
at 3dd96b4d7 models 670 versus 727 launches saving 328.32 CPU s,
at high risk. Its S import saving of 443650 B replaces 538254 B,
so it costs 94604 B of S room before repricing all schedule-sensitive
cuts. HP, HC and ND nominally provide 95589 B together, barely
covering that cost. Do not book the combination without rescoring
the new order. No clean checking or peak result is claimed.
